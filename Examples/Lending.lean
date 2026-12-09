/-
  Examples.Lending
  Collateralized Solana Lending Protocol written in Lean 4 with kernel-checked LTV
  solvency and debt-reduction proofs.

  Features:
  - Dynamic slot-based borrow interest accrual via `sol_get_clock_sysvar`
  - Supports SPL Token and SPL Token-2022 collateral & borrow assets via `transfer_checked` CPI
  - PDA-signed vault withdrawals (`["lend", market_key, bump]`)
  - Full lifecycle: InitMarket, Deposit, Borrow (LTV-checked), Repay, Liquidate (with bonus!)

  Market State Layout (120 bytes):
    [0]       initialized : u8
    [1]       bump        : u8
    [2]       colDecimals : u8
    [3]       debtDecimals: u8
    [4..6]    maxLtvBps   : u16 (e.g. 7500 = 75%)
    [6..8]    liqBonusBps : u16 (e.g. 500 = 5%)
    [8..16]   ratePerSlot : u64 (1e9 scaled per slot)
    [16..24]  colPrice    : u64 (1e6 scaled: debt units per collateral unit)
    [24..32]  lastSlot    : u64
    [32..40]  totalDep    : u64
    [40..48]  totalBorrow : u64
    [48..56]  cumIndex    : u64 (1e9 scaled, starts at 1_000_000_000)
    [56..88]  colVault    : Pubkey
    [88..120] debtVault   : Pubkey

  Obligation State Layout (56 bytes):
    [0..32]   owner       : Pubkey
    [32..40]  collateral  : u64
    [40..48]  debtShares  : u64 (principal scaled at debtIndex)
    [48..56]  debtIndex   : u64
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Examples.Lending

private abbrev tagLend   : UInt32 := 0x646e656c -- "lend" LE
private abbrev indexBase : UInt64 := 1000000000 -- 1e9
private abbrev priceBase : UInt64 := 1000000    -- 1e6

-- Market offsets (exact 128 bytes = 16 words)
private abbrev mSize     : UInt64 := 128
private abbrev mInit     : UInt64 := 0
private abbrev mBump     : UInt64 := 1
private abbrev mColDec   : UInt64 := 2
private abbrev mDebtDec  : UInt64 := 3
private abbrev mLtvBps   : UInt64 := 4
private abbrev mLiqBonus : UInt64 := 6
private abbrev mRate     : UInt64 := 8
private abbrev mPrice    : UInt64 := 16
private abbrev mLastSlot : UInt64 := 24
private abbrev mTotDep   : UInt64 := 32
private abbrev mTotBor   : UInt64 := 40
private abbrev mCumIdx   : UInt64 := 48
private abbrev mColVault : UInt64 := 56
private abbrev mDebtVault: UInt64 := 88

-- Obligation offsets (exact 64 bytes = 8 words; distinct size & magic from Market!)
private abbrev oSize     : UInt64 := 64
private abbrev oOwner    : UInt64 := 0
private abbrev oCol      : UInt64 := 32
private abbrev oDebt     : UInt64 := 40
private abbrev oIdx      : UInt64 := 48
private abbrev oMagic    : UInt64 := 56
private abbrev MAGIC_OBL : UInt8  := 2

@[noinline] private def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 1) Err.uninitializedAccount

@[noinline] private def checkObligation (obl : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable obl) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr obl) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen obl) == oSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 obl oMagic) == MAGIC_OBL) Err.uninitializedAccount

/-- Read current slot via `sol_get_clock_sysvar` (40B stack buffer, 0 heap). -/
@[inline] private def readCurrentSlot : SolanaM UInt64 := do
  let clkBuf ← stackAlloc 40
  let rc ← getClock clkBuf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 clkBuf 0

/-- Accrue global market interest from `lastSlot` to `curSlot` and return updated `cumIndex`. -/
@[inline] private def accrueInterest (market : AccountView) : SolanaM UInt64 := do
  let curSlot  ← readCurrentSlot
  let lastSlot ← AccountView.readDataU64 market mLastSlot
  let cumIdx   ← AccountView.readDataU64 market mCumIdx
  if curSlot > lastSlot then
    let dt   := curSlot - lastSlot
    let rate ← AccountView.readDataU64 market mRate
    let deltaIdx ← mulDiv64 cumIdx (dt * rate) indexBase
    let newIdx ← checkedAdd64 cumIdx deltaIdx
    AccountView.writeDataU64 market mCumIdx newIdx
    AccountView.writeDataU64 market mLastSlot curSlot
    return newIdx
  else
    return cumIdx

/-- Refresh an obligation's accrued debt against `curIdx`. -/
@[inline] private def refreshDebt (obl : AccountView) (curIdx : UInt64) : SolanaM UInt64 := do
  let debt ← AccountView.readDataU64 obl oDebt
  let oidx ← AccountView.readDataU64 obl oIdx
  if debt == 0 || oidx == 0 || curIdx <= oidx then
    AccountView.writeDataU64 obl oIdx curIdx
    return debt
  else
    let accrued ← mulDiv64 debt curIdx oidx
    AccountView.writeDataU64 obl oDebt accrued
    AccountView.writeDataU64 obl oIdx curIdx
    return accrued

/-- Pure health check predicate for formal verification: is `debt` within `maxLtvBps` of `colValue`? -/
def isHealthyNat (colAmount colPrice maxLtvBps debt : Nat) : Prop :=
  let colVal := (colAmount * colPrice) / 1000000
  let maxBorrow := (colVal * maxLtvBps) / 10000
  debt ≤ maxBorrow

@[noinline] private def handleInitMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let market    := a0
  let colVault  ← AccountView.nextCursor market
  let debtVault ← AccountView.nextCursor colVault
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr colVault) (AccountView.keyPtr debtVault))) Err.invalidArgument
  SolanaM.require (ixLen >= 24) Err.invalidInstructionData
  let bump     ← loadU8  ixPtr 1
  let colDec   ← loadU8  ixPtr 2
  let debtDec  ← loadU8  ixPtr 3
  let ltvBps   ← loadU16 ixPtr 4
  let liqBonus ← loadU16 ixPtr 6
  let rate     ← loadU64 ixPtr 8
  let price    ← loadU64 ixPtr 16
  SolanaM.require (ltvBps > 0 && ltvBps <= 9500) Err.invalidArgument
  let curSlot  ← readCurrentSlot
  zeroWords (AccountView.dataPtr market) 0 (mSize >>> 3)
  AccountView.writeDataU8  market mInit 1
  AccountView.writeDataU8  market mBump bump
  AccountView.writeDataU8  market mColDec colDec
  AccountView.writeDataU8  market mDebtDec debtDec
  storeU16 (AccountView.dataPtr market) mLtvBps ltvBps
  storeU16 (AccountView.dataPtr market) mLiqBonus liqBonus
  AccountView.writeDataU64 market mRate rate
  AccountView.writeDataU64 market mPrice price
  AccountView.writeDataU64 market mLastSlot curSlot
  AccountView.writeDataU64 market mTotDep 0
  AccountView.writeDataU64 market mTotBor 0
  AccountView.writeDataU64 market mCumIdx indexBase
  pubkeyCopy (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)
  pubkeyCopy (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)

@[noinline] private def handleDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user       := a0
  let market     ← AccountView.nextCursor user
  let obl        ← AccountView.nextCursor market
  let colMint    ← AccountView.nextCursor obl
  let colVault   ← AccountView.nextCursor colMint
  let userCol    ← AccountView.nextCursor colVault
  let colTokProg ← AccountView.nextCursor userCol

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  SolanaM.require (← AccountView.isWritable obl) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr obl) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen obl) == oSize) Err.invalidAccountData
  checkTokenOr2022Prog colTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userCol) (AccountView.keyPtr colVault))) Err.invalidArgument

  let amount ← loadU64 ixPtr 1
  SolanaM.require (amount > 0) Err.invalidArgument

  let curIdx ← accrueInterest market
  let magic  ← AccountView.readDataU8 obl oMagic
  if magic == 0 then
    -- Zero ALL 64 bytes before writing fields so dirty buffers can never inflate `oCol` or `oDebt`!
    zeroWords (AccountView.dataPtr obl) 0 (oSize >>> 3)
    AccountView.writeDataU8  obl oMagic MAGIC_OBL
    pubkeyCopy (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)
    AccountView.writeDataU64 obl oIdx curIdx
  else
    SolanaM.require (magic == MAGIC_OBL) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)) Err.illegalOwner

  let colDec ← AccountView.readDataU8 market mColDec
  tokenTransferChecked colTokProg userCol colMint colVault user amount colDec

  let oldCol ← AccountView.readDataU64 obl oCol
  let newCol ← checkedAdd64 oldCol amount
  AccountView.writeDataU64 obl oCol newCol
  let oldTot ← AccountView.readDataU64 market mTotDep
  let newTot ← checkedAdd64 oldTot amount
  AccountView.writeDataU64 market mTotDep newTot

@[noinline] private def handleBorrow (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user        := a0
  let market      ← AccountView.nextCursor user
  let pdaAuth     ← AccountView.nextCursor market
  let obl         ← AccountView.nextCursor pdaAuth
  let debtMint    ← AccountView.nextCursor obl
  let debtVault   ← AccountView.nextCursor debtMint
  let userDebt    ← AccountView.nextCursor debtVault
  let debtTokProg ← AccountView.nextCursor userDebt

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument

  let amount ← loadU64 ixPtr 1
  SolanaM.require (amount > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let newDebt ← checkedAdd64 curDebt amount

  let col    ← AccountView.readDataU64 obl oCol
  let price  ← AccountView.readDataU64 market mPrice
  let ltvBps ← loadU16 (AccountView.dataPtr market) mLtvBps
  let colVal ← mulDiv64 col price priceBase
  let maxBor ← mulDiv64 colVal ltvBps.toUInt64 10000
  SolanaM.require (newDebt <= maxBor) Err.insufficientFunds

  let bump    ← AccountView.readDataU8 market mBump
  let debtDec ← AccountView.readDataU8 market mDebtDec
  tokenTransferCheckedSigned debtTokProg debtVault debtMint userDebt pdaAuth amount debtDec tagLend (AccountView.keyPtr market) bump

  AccountView.writeDataU64 obl oDebt newDebt
  let totBor ← AccountView.readDataU64 market mTotBor
  let newTot ← checkedAdd64 totBor amount
  AccountView.writeDataU64 market mTotBor newTot

@[noinline] private def handleRepay (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user        := a0
  let market      ← AccountView.nextCursor user
  let obl         ← AccountView.nextCursor market
  let debtMint    ← AccountView.nextCursor obl
  let debtVault   ← AccountView.nextCursor debtMint
  let userDebt    ← AccountView.nextCursor debtVault
  let debtTokProg ← AccountView.nextCursor userDebt

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument

  let reqAmt ← loadU64 ixPtr 1
  SolanaM.require (reqAmt > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let payAmt  := if reqAmt <= curDebt then reqAmt else curDebt
  SolanaM.require (payAmt > 0) Err.invalidArgument

  let debtDec ← AccountView.readDataU8 market mDebtDec
  tokenTransferChecked debtTokProg userDebt debtMint debtVault user payAmt debtDec

  AccountView.writeDataU64 obl oDebt (curDebt - payAmt)
  let totBor ← AccountView.readDataU64 market mTotBor
  let newTot := if totBor >= payAmt then totBor - payAmt else 0
  AccountView.writeDataU64 market mTotBor newTot

@[noinline] private def handleLiquidate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let liq         := a0
  let market      ← AccountView.nextCursor liq
  let pdaAuth     ← AccountView.nextCursor market
  let obl         ← AccountView.nextCursor pdaAuth
  let debtMint    ← AccountView.nextCursor obl
  let colMint     ← AccountView.nextCursor debtMint
  let debtVault   ← AccountView.nextCursor colMint
  let colVault    ← AccountView.nextCursor debtVault
  let liqDebt     ← AccountView.nextCursor colVault
  let liqCol      ← AccountView.nextCursor liqDebt
  let debtTokProg ← AccountView.nextCursor liqCol
  let colTokProg  ← AccountView.nextCursor debtTokProg

  SolanaM.require (← AccountView.isSigner liq) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  checkTokenOr2022Prog colTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr liqDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr liqCol)  (AccountView.keyPtr colVault)))  Err.invalidArgument

  let repayAmt ← loadU64 ixPtr 1
  SolanaM.require (repayAmt > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let col     ← AccountView.readDataU64 obl oCol
  let price   ← AccountView.readDataU64 market mPrice
  let ltvBps  ← loadU16 (AccountView.dataPtr market) mLtvBps
  let bonusBps← loadU16 (AccountView.dataPtr market) mLiqBonus

  let colVal ← mulDiv64 col price priceBase
  let maxBor ← mulDiv64 colVal ltvBps.toUInt64 10000
  SolanaM.require (curDebt > maxBor) Err.invalidArgument
  SolanaM.require (repayAmt <= curDebt) Err.invalidArgument

  let debtWithBonus ← mulDiv64 repayAmt (10000 + bonusBps.toUInt64) 10000
  let seizeRaw ← mulDiv64 debtWithBonus priceBase price
  let seizeCol := if seizeRaw <= col then seizeRaw else col

  let bump    ← AccountView.readDataU8 market mBump
  let debtDec ← AccountView.readDataU8 market mDebtDec
  let colDec  ← AccountView.readDataU8 market mColDec

  tokenTransferChecked debtTokProg liqDebt debtMint debtVault liq repayAmt debtDec
  tokenTransferCheckedSigned colTokProg colVault colMint liqCol pdaAuth seizeCol colDec tagLend (AccountView.keyPtr market) bump

  AccountView.writeDataU64 obl oDebt (curDebt - repayAmt)
  AccountView.writeDataU64 obl oCol (col - seizeCol)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitMarket a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleBorrow a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleRepay a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 12) Err.notEnoughAccountKeys
    handleLiquidate a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Clamping the requested repayment to the current debt gives a non-increasing debt balance. -/
theorem lending_repay_monotone (curDebt reqAmt : Nat) :
    let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
    curDebt - payAmt ≤ curDebt ∧ (reqAmt ≥ curDebt → curDebt - payAmt = 0) := by
  dsimp only
  split <;> omega

/-- A position satisfying `isHealthyNat` has debt at or below the rounded borrowing limit. -/
theorem lending_healthy_cannot_be_liquidated (colAmount colPrice maxLtvBps debt : Nat)
    (h : isHealthyNat colAmount colPrice maxLtvBps debt) :
    ¬ (debt > ((colAmount * colPrice) / 1000000 * maxLtvBps) / 10000) := by
  unfold isHealthyNat at h
  omega

section HandlerProofs

open LeanSVM.Verify

private theorem stepSerializedCursor {s t : SvmState} {input ixLen : UInt64} {accounts : List SerializedAccSpec}
    (valid : ValidSerializedInput s input accounts ixLen) {i : Nat} (hi : i < accounts.length)
    {next : AccountView → SolanaM Unit}
    (run : (AccountView.nextCursor (accPtr input accounts i) >>= next) s = .ok () t) :
    next (accPtr input accounts (i + 1)) s = .ok () t := by
  obtain ⟨acc, cursor, tail⟩ := SymExec.step_nextCursor run
  rw [valid.nextCursor_at hi] at cursor
  cases cursor
  exact tail

private theorem dataWord (account : AccountView) (offset : UInt64) :
    account + (ABI.accDataOffset + offset) = AccountView.dataPtr account + offset :=
  (UInt64.add_assoc ..).symm

private theorem stack_spent {s t : SvmState} {bytes : UInt64} (room : bytes.toNat ≤ s.stackSp.toNat)
    (step : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - bytes) :
    s.stackSp.toNat ≤ t.stackSp.toNat + bytes.toNat := by
  rcases step with h | h
  · rw [h]; omega
  · rw [h, u64_sub_toNat_noWrap room]; omega

private theorem accrueInterest_stack {market : AccountView} {s t : SvmState} {idx : UInt64}
    (room : 48 ≤ s.stackSp.toNat) (run : accrueInterest market s = .ok idx t) :
    s.stackSp.toNat ≤ t.stackSp.toNat + 48 := by
  unfold accrueInterest at run
  obtain ⟨slot, clock, tick, run⟩ := (bind_ok_iff ..).mp run
  have clockRun : getClockSlot s = .ok slot clock := by
    simpa only [readCurrentSlot, getClockSlot, loadU64, UInt64.add_zero] using tick
  have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by change 40 ≤ _; omega)
  have nonzero : s.stackSp - 40 ≠ 0 := by
    intro eq
    rw [eq] at sub
    change 0 = s.stackSp.toNat - 40 at sub
    omega
  have clockSp := (getClockSlot_ok_spec slot s clock (by omega) nonzero clockRun).2.1
  have clockNat : clock.stackSp.toNat = s.stackSp.toNat - 40 := by
    exact (congrArg UInt64.toNat clockSp).trans sub
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  split at run
  · replace run := PeelFrameAuto.bind_readDataU64_ok run
    obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
    have room8 : (8 : UInt64).toNat ≤ clock.stackSp.toNat := by change 8 ≤ _; omega
    have spent := stack_spent room8 (mulDiv64_ok_spec _ _ _ _ _ _ room8 mul).2.2.1
    replace run := (SymExec.step_checkedAdd64 run).2
    simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff] at run
    obtain ⟨⟨⟩, _, rfl, ⟨⟩, _, rfl, _, rfl⟩ := run
    change s.stackSp.toNat ≤ mid.stackSp.toNat + 48
    change clock.stackSp.toNat ≤ mid.stackSp.toNat + 8 at spent
    omega
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    omega

private theorem refreshDebt_spec {obl : AccountView} {idx debt : UInt64} {s t : SvmState}
    (run : refreshDebt obl idx s = .ok debt t) :
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
      ((AccountView.dataPtr obl).toNat + 56 ≤ 2 ^ 64 → t.readU64 (AccountView.dataPtr obl + oDebt) = debt) := by
  unfold refreshDebt at run
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  split at run
  · simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff, dataWord] at run
    obtain ⟨⟨⟩, _, rfl, rfl, rfl⟩ := run
    refine ⟨Or.inl rfl, fun fit => ?_⟩
    rw [readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by change _ + 40 + 8 ≤ _; omega) fit]
  · obtain ⟨q, mid, div, run⟩ := (bind_ok_iff ..).mp run
    simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff, dataWord] at run
    obtain ⟨⟨⟩, _, rfl, ⟨⟩, _, rfl, rfl, rfl⟩ := run
    constructor
    · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ div with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro fit
      rw [readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by change _ + 40 + 8 ≤ _; omega) fit,
        readU64_writeU64_same']

private theorem serializedDataLen {s : SvmState} {input ixLen : UInt64} {accounts : List SerializedAccSpec}
    (valid : ValidSerializedInput s input accounts ixLen) {i : Nat} (hi : i < accounts.length)
    (nonDup : (accounts[i]'hi).isDup = false) :
    s.readU64 (accPtr input accounts i + ABI.accDataLenOffset) = (accounts[i]'hi).dataLen := by
  have slot := valid.slotsValid i hi
  simp only [ValidAccSlot, nonDup, Bool.false_eq_true, ↓reduceIte] at slot
  exact slot.2.2.2.2.2.2.2.1

/-- Successful repayment strictly reduces the refreshed debt, and clears it for a full repayment. -/
theorem handleRepay_debt_decreases {s t : SvmState} {input progId ixPtr ixLen : UInt64}
    {accounts : List SerializedAccSpec} (valid : ValidSerializedInput s input accounts ixLen)
    (count : 7 ≤ accounts.length)
    (marketSlot : (accounts[1]'(by omega)).isDup = false) (oblSlot : (accounts[2]'(by omega)).isDup = false)
    (run : handleRepay (accPtr input accounts 0) progId ixPtr ixLen s = .ok () t) :
    let market := accPtr input accounts 1
    let obl := accPtr input accounts 2
    let debtWord := AccountView.dataPtr obl + oDebt
    ∃ curIdx accrued curDebt refreshed,
      accrueInterest market s = .ok curIdx accrued ∧ refreshDebt obl curIdx accrued = .ok curDebt refreshed ∧
      refreshed.readU64 debtWord = curDebt ∧
      let reqAmt := s.readU64 (ixPtr + 1)
      let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
      (t.readU64 debtWord).toNat = curDebt.toNat - payAmt.toNat ∧
      t.readU64 debtWord < refreshed.readU64 debtWord ∧ (curDebt ≤ reqAmt → t.readU64 debtWord = 0) := by
  dsimp only
  unfold handleRepay at run
  replace run := (SymExec.step_require run).2
  iterate 6 replace run := stepSerializedCursor valid (by omega) run
  simp only [checkMarket, checkObligation, bind_assoc] at run
  svm_symexec run
  have mLen := (serializedDataLen valid _ marketSlot).symm.trans
    (show s.readU64 (accPtr input accounts 1 + ABI.accDataLenOffset) = mSize by assumption)
  have oLen := (serializedDataLen valid _ oblSlot).symm.trans
    (show s.readU64 (accPtr input accounts 2 + ABI.accDataLenOffset) = oSize by assumption)
  obtain ⟨layout, mFit, oFit⟩ := valid.data_disjoint _ _ (by decide) marketSlot oblSlot
  rw [mLen, oLen] at layout
  rw [mLen] at mFit
  rw [oLen] at oFit
  let market := AccountView.dataPtr (accPtr input accounts 1)
  let obl := AccountView.dataPtr (accPtr input accounts 2)
  change market.toNat + (128 + 10240) < 2 ^ 64 at mFit
  change obl.toNat + (64 + 10240) < 2 ^ 64 at oFit
  have totalAddr : (market + mTotBor).toNat = market.toNat + 40 :=
    u64_add_toNat_noWrap (by change market.toNat + 40 < _; omega)
  have debtAddr : (obl + oDebt).toNat = obl.toNat + 40 :=
    u64_add_toNat_noWrap (by change obl.toNat + 40 < _; omega)
  have totalFit : (market + mTotBor).toNat + 8 ≤ 2 ^ 64 := by omega
  have debtFit : (obl + oDebt).toNat + 8 ≤ 2 ^ 64 := by omega
  change market.toNat + (128 + 10240) ≤ obl.toNat ∨ obl.toNat + (64 + 10240) ≤ market.toNat at layout
  have disjoint : spansDisjoint (market + mTotBor) 8 (obl + oDebt) 8 := by
    change (market + mTotBor).toNat + 8 ≤ (obl + oDebt).toNat ∨
      (obl + oDebt).toNat + 8 ≤ (market + mTotBor).toNat
    omega
  obtain ⟨curIdx, accrued, accrual, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨curDebt, refreshed, refresh, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨positive, run⟩ := SymExec.step_require run
  replace run := PeelFrameAuto.bind_readDataU8_ok run
  obtain ⟨⟨⟩, transferred, _, run⟩ := (bind_ok_iff ..).mp run
  simp only [AccountView.writeDataU64, AccountView.readDataU64] at run
  obtain ⟨written, word, _, _, run⟩ := SymExec.step_storeU64 run
  replace run := SymExec.step_loadU64 run
  have final := (rawStoreU64_ok_iff ..).mp run
  simp only [dataWord] at word final
  let reqAmt := s.readU64 (ixPtr + 1)
  let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
  have post : t.readU64 (AccountView.dataPtr (accPtr input accounts 2) + oDebt) = curDebt - payAmt := by
    rw [final, readU64_writeU64_disjoint_span _ _ _ _ totalFit debtFit disjoint, word, readU64_writeU64_same']
  have payLe : payAmt ≤ curDebt := by
    dsimp only [payAmt]
    split <;> rename_i h
    · exact h
    · exact UInt64.le_refl _
  have payPos : 0 < payAmt.toNat := by
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true positive)
  have subNat := UInt64.toNat_sub_of_le _ _ payLe
  have refreshedDebt := (refreshDebt_spec refresh).2 (by change obl.toNat + 56 ≤ _; omega)
  refine ⟨curIdx, accrued, curDebt, refreshed, accrual, refresh, refreshedDebt, ?_, ?_, ?_⟩
  · rw [post, subNat]
  · rw [post, refreshedDebt, UInt64.lt_iff_toNat_lt, subNat]
    have := UInt64.le_iff_toNat_le.mp payLe
    omega
  · intro covers
    rw [post]
    apply UInt64.toNat_inj.mp
    rw [subNat]
    have hCovers := UInt64.le_iff_toNat_le.mp covers
    by_cases h : reqAmt ≤ curDebt
    · rw [show payAmt = reqAmt from ite_eq_left h]
      exact Nat.sub_eq_zero_of_le hCovers
    · rw [show payAmt = curDebt from ite_eq_right h, Nat.sub_self]
      rfl

/-- Successful liquidation requires debt above the computed LTV limit. With room for the clock and
four arithmetic scratch slots, the limit is exactly the floor used by `isHealthyNat`. -/
theorem handleLiquidate_requires_unhealthy {s t : SvmState} {input progId ixPtr ixLen : UInt64}
    {accounts : List SerializedAccSpec} (valid : ValidSerializedInput s input accounts ixLen)
    (count : 12 ≤ accounts.length)
    (run : handleLiquidate (accPtr input accounts 0) progId ixPtr ixLen s = .ok () t) :
    let market := accPtr input accounts 1
    let obl := accPtr input accounts 3
    ∃ curIdx accrued curDebt refreshed colVal valued maxBor checked,
      accrueInterest market s = .ok curIdx accrued ∧ refreshDebt obl curIdx accrued = .ok curDebt refreshed ∧
      let col := refreshed.readU64 (AccountView.dataPtr obl + oCol)
      let price := refreshed.readU64 (AccountView.dataPtr market + mPrice)
      let ltv := refreshed.readU16 (AccountView.dataPtr market + mLtvBps)
      mulDiv64 col price priceBase refreshed = .ok colVal valued ∧
      mulDiv64 colVal ltv.toUInt64 10000 valued = .ok maxBor checked ∧ curDebt > maxBor ∧
      (72 ≤ s.stackSp.toNat →
        maxBor.toNat = ((col.toNat * price.toNat) / 1000000 * ltv.toNat) / 10000 ∧
        ¬ isHealthyNat col.toNat price.toNat ltv.toNat curDebt.toNat) := by
  dsimp only
  unfold handleLiquidate at run
  replace run := (SymExec.step_require run).2
  iterate 11 replace run := stepSerializedCursor valid (by omega) run
  simp only [checkMarket, checkObligation, bind_assoc] at run
  svm_symexec run
  obtain ⟨curIdx, accrued, accrual, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨curDebt, refreshed, refresh, run⟩ := (bind_ok_iff ..).mp run
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  iterate 2 replace run := SymExec.step_loadU16 run
  obtain ⟨colVal, valued, computeValue, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨maxBor, checked, computeMax, run⟩ := (bind_ok_iff ..).mp run
  simp only [dataWord] at computeValue
  have unhealthy := of_decide_eq_true (SymExec.step_require run).1
  refine ⟨curIdx, accrued, curDebt, refreshed, colVal, valued, maxBor, checked, accrual, refresh,
    computeValue, computeMax, unhealthy, ?_⟩
  intro room
  have accruedRoom := accrueInterest_stack (by omega) accrual
  have refreshedRoom : 16 ≤ refreshed.stackSp.toNat := by
    have spent := stack_spent (by change 8 ≤ _; omega) (refreshDebt_spec refresh).1
    change accrued.stackSp.toNat ≤ refreshed.stackSp.toNat + 8 at spent
    omega
  have valueSpec := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) computeValue
  have valuedRoom : 8 ≤ valued.stackSp.toNat := by
    have spent := stack_spent (by change 8 ≤ _; omega) valueSpec.2.2.1
    change refreshed.stackSp.toNat ≤ valued.stackSp.toNat + 8 at spent
    omega
  have maxSpec := (mulDiv64_ok_spec _ _ _ _ _ _ valuedRoom computeMax).2.1
  rw [valueSpec.2.1] at maxSpec
  refine ⟨by simpa [priceBase] using maxSpec, fun healthy => ?_⟩
  have debtAbove := UInt64.lt_iff_toNat_lt.mp unhealthy
  rw [maxSpec] at debtAbove
  exact lending_healthy_cannot_be_liquidated _ _ _ _ healthy (by simpa [priceBase] using debtAbove)

end HandlerProofs

open LeanSVM.Verify LoopAuto in
private theorem zeroObligation_lt (p : Ptr) : ∀ (i : UInt64) (_ : Unit), i < 8 →
    zeroWords p (i * 8) (UInt64.ofNat (8 - i.toNat)) =
      storeU64 p (i * 8) 0 >>= fun _ => zeroWords p ((i + 1) * 8) (UInt64.ofNat (8 - (i + 1).toNat)) := by
  intro i _ hi
  have hiNat := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 8 at hiNat
  have hCount : (UInt64.ofNat (8 - i.toNat)).toNat = 8 - i.toNat :=
    UInt64.toNat_ofNat_of_lt (by change 8 - i.toNat < 2 ^ 64; omega)
  have hNonzero : (UInt64.ofNat (8 - i.toNat) == 0) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := congrArg UInt64.toNat (beq_iff_eq.mp h)
    change (UInt64.ofNat (8 - i.toNat)).toNat = 0 at this
    omega
  have hNext : UInt64.ofNat (8 - i.toNat) - 1 = UInt64.ofNat (8 - (i + 1).toNat) := by
    have hNextCount : (UInt64.ofNat (8 - (i + 1).toNat)).toNat = 8 - (i + 1).toNat :=
      UInt64.toNat_ofNat_of_lt (by change 8 - (i + 1).toNat < 2 ^ 64; omega)
    have hOne : (1 : UInt64) ≤ UInt64.ofNat (8 - i.toNat) := UInt64.le_iff_toNat_le.mpr (by
      change 1 ≤ (UInt64.ofNat (8 - i.toNat)).toNat
      omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hOne, hCount, hNextCount, idx_succ_toNat hi]
    change 8 - i.toNat - 1 = 8 - (i.toNat + 1)
    omega
  conv => lhs; rw [zeroWords]
  simp only [hNonzero, Bool.false_eq_true, ↓reduceDIte, hNext, UInt64.add_mul, UInt64.one_mul]

private theorem zeroObligation_ge (p : Ptr) : ∀ (i : UInt64) (_ : Unit), ¬ i < 8 →
    zeroWords p (i * 8) (UInt64.ofNat (8 - i.toNat)) = pure () := by
  intro i _ hi
  have hCount : 8 - i.toNat = 0 := by
    have h := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
    change ¬ i.toNat < 8 at h
    omega
  rw [hCount, show UInt64.ofNat 0 = 0 from rfl]
  unfold zeroWords
  rfl

open LeanSVM.Verify LoopAuto in
/-- Zeroing a fresh obligation clears all eight words, regardless of their initial contents. -/
theorem zeroObligation_words (p : Ptr) {s t : SvmState} (fit : p.toNat + 64 < 2 ^ 64)
    (run : zeroWords p 0 (oSize >>> 3) s = .ok () t) :
    ∀ j : UInt64, j < 8 → t.readU64 (p + j * 8) = 0 := by
  have h : zeroWords p ((0 : UInt64) * 8) (UInt64.ofNat (8 - (0 : UInt64).toNat)) s = .ok () t := run
  have hSpan : p.toNat + (8 : UInt64).toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := Nat.le_of_lt fit
  svm_loop_inv (zeroObligation_lt p) (zeroObligation_ge p)
    (fun i _ st => ∀ j : UInt64, j < i → st.readU64 (p + j * 8) = 0)
    (fun _ st => ∀ j : UInt64, j < 8 → st.readU64 (p + j * 8) = 0)
  · intro i _ st _ st' hi hZero hStore j hj
    obtain rfl := (storeU64_ok_iff ..).mp hStore
    have hAddr : (p + i * 8).toNat = p.toNat + i.toNat * 8 := u64_stride_addr hSpan hi
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have hjNat : j.toNat < (i + 1).toNat := UInt64.lt_iff_toNat_lt.mp hj
    rw [idx_succ_toNat hi] at hjNat
    by_cases hji : j < i
    · have hjLt := UInt64.lt_trans hji hi
      have hOldAddr : (p + j * 8).toNat = p.toNat + j.toNat * 8 := u64_stride_addr hSpan hjLt
      have hjiNat : j.toNat < i.toNat := UInt64.lt_iff_toNat_lt.mp hji
      have hDisj : spansDisjoint (p + i * 8) 8 (p + j * 8) 8 :=
        Or.inr (show (p + j * 8).toNat + 8 ≤ (p + i * 8).toNat by omega)
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisj]
      exact hZero j hji
    · have hjEq : j = i := UInt64.toNat_inj.mp (by
        have h : ¬ j.toNat < i.toNat := fun h => hji (UInt64.lt_iff_toNat_lt.mpr h)
        omega)
      subst j
      exact readU64_writeU64_same' _ _ _

/-- Formal `SvmState.mem` theorem: Fresh obligation initialization from ANY dirty 64-byte buffer
    (e.g. nonzero residual `oCol` / `oDebt`) ALWAYS zeroes both `oCol` and `oDebt`, so crediting
    `amount` yields `oCol = amount` and `oDebt = 0`! -/
theorem lending_initObligation_zero_inits_dirty_mem
    (oData userKey : Ptr) (curIdx amount : UInt64) (s s' : SvmState)
    (hvalid : oData.toNat + 64 < 2 ^ 64)
    (h : (do
        zeroWords oData 0 (oSize >>> 3)
        storeU8  oData oMagic MAGIC_OBL
        pubkeyCopy (oData + oOwner) userKey
        storeU64 oData oIdx curIdx
        let oldCol ← loadU64 oData oCol
        let newCol ← checkedAdd64 oldCol amount
        storeU64 oData oCol newCol) s = .ok () s') :
    s'.readU64 (oData + oCol) = amount ∧ s'.readU64 (oData + oDebt) = 0 := by
  svm_symexec h
  have hZero := zeroObligation_words oData hvalid hzero
  have hCol1 : s₁.readU64 (oData + oCol) = 0 := hZero 4 (by decide)
  have hDebt1 : s₁.readU64 (oData + oDebt) = 0 := hZero 5 (by decide)
  have hCol4 : s₄.readU64 (oData + oCol) = s₁.readU64 (oData + oCol) := by svm_frame_close
  have hDebt' : s'.readU64 (oData + oDebt) = s₁.readU64 (oData + oDebt) := by svm_frame_close
  exact ⟨by rw [hs₅, SvmState.readU64_writeU64_same, hCol4, hCol1, UInt64.zero_add], by rw [hDebt', hDebt1]⟩

open LeanSVM.Verify in
/-- A successful `InitMarket` has three account slots and commits the checked writable market. -/
theorem entrypoint_initMarket_agave_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 40)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (tag : byteArrayRead ix 0 = 0)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let c' := commitTx c metas signers t
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c c' signers ∧ 3 ≤ metas.length ∧
    ∃ market : Fin metas.length, market.val = 0 ∧ c'.accts (env.key market) =
      some (readChainAcctFromSlot t (env.key market) (env.slotPtr 0) (env.acct market).executable) := by
  have step := env.target_step (pda := pda) (inbound := inbound) (guard := guard) signed run
  have hTag : s.readU8 (env.toTxEnv.ixSlice.ptr + 0) = 0 := by
    change s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = 0
    rw [env.hSer, serializeTxWithCpi_default]
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId env.hBounds 0 (by omega)
    rwa [show UInt64.ofNat 0 = 0 from rfl, tag] at hByte
  svm_peel_accounts run with env
  have dispatch := SymExec.step_loadU8 run
  rw [hTag] at dispatch
  simp only [beq_self_eq_true, ↓reduceIte] at dispatch
  obtain ⟨count, initRun⟩ := SymExec.step_require dispatch
  have hCount : 3 ≤ metas.length := by
    have hMin := UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
    change 3 ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat at hMin
    rwa [h_count_toNat, txAccSpecs_length] at hMin
  unfold handleInitMarket at initRun
  svm_symexec initRun 2
  let market : Fin metas.length := ⟨0, by omega⟩
  have writable : env.isWritable market.val = true :=
    (SymExec.step_require (SymExec.step_isWritable initRun)).1
  exact ⟨step, hCount, market, rfl, env.commit_writable market t (env.writable_of_check writable)⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Lending.")

end Examples.Lending
