## §29. TxEnv and DispatchAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.DispatchAuto`. The runtime account database is
`Chain`. Index the environment by its original transaction arguments, pre-state, and stack
budget. The default CPI handler is the one used by `serializeTx`. An explicit final
`VerifyCpiHandler` parameter selects `serializeTxWithCpi`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.DispatchAuto LeanSVM.Verify.MathSpecs

#check @TxEnv.iff_hypotheses
#check @AgaveTxEnv.iff_hypotheses
#check @AgaveTxEnv.ofBounds
#check @TxEnv.disjoint_slots
#check @AgaveTxEnv.commit_frame
#check @AgaveTxEnv.commit_modified
#check @AgaveTxEnv.commit_unmodified
#check @AgaveTxEnv.commit_writable

example {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (env : TxEnv c m sg ix pid s 32) :
    ValidSerializedInput s ACC_MEM_LO (txAccSpecs c m sg) (UInt64.ofNat ix.size) := by
  svm_tx_env env
  svm_agave_close

example {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s : SvmState} (env : TxEnv c m sg ix pid s 32) :
    Input.parseIxOnly ACC_MEM_LO s =
      .ok (UInt64.ofNat m.length, env.slotPtr 0, env.ixSlice, env.progIdPtr) s := by
  svm_fwd_run using [env.fwd_parseIxOnly]

example {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s t : SvmState} (env : TxEnv c m sg ix pid s 32)
    (run : ConstructiveAuto.requireDataLen (env.slotPtr 0) 16 Err.invalidAccountData s = .ok () t) :
    env.dataLen 0 = 16 := by
  svm_symexec run
  assumption
```

`svm_tx_env` exposes the serialization, validity, distinctness, and stack proofs. For an
`AgaveTxEnv` it also exposes `hTxBounds` and `txSlots`. The registered parser rule can infer
the transaction arguments when the state is written as `serializeTxWithCpi …` and the validity
proof is in scope. At an abstract pre-state, pass the specialized rule as shown above.
`svm_symexec` also accepts the usual `StackRoom` and guard facts from the exposed context.

`AgaveTxEnv.commit_frame` takes the data-only frame, writable proofs, and coverage of absent
writable keys. Its projections preserve exact committed readbacks and clean-key lookups.
`commit_writable` reads the actual committed slot when CPI can change account metadata.

### Account prefixes

`svm_peel_accounts` replaces the successful-run hypothesis with the remaining execution.
It handles `parseIxOnly` and `parseStrict3` through `parseStrict8`, cursor steps, and SDK
account guards. Cursor facts are named `h_acc_0`, `h_acc_1`, and so on. Successful non-dup,
signer, writable, owner, length, and magic checks produce `h_nd_i`, `h_sig_i`, `h_wr_i`,
`h_own_i`, `h_len_i`, and `h_magic_i` at the corresponding slot. The count guard or a
local bound justifies each cursor step. A raw `ValidSerializedInput` proof also works
for handlers that accept duplicate metas.

```lean
#check @AccountCursorChain.of_valid

example {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s t : SvmState} (env : TxEnv c m sg ix pid s 0)
    (run : (do
      let (a, b, _, _, _) ← Input.parseStrict3 ACC_MEM_LO
      checkSigner b
      checkOwnedMagic a env.progIdPtr 16 42) s = .ok () t) :
    s.readU8 (env.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU64 (env.slotPtr 0 + ABI.accDataLenOffset) = 16 := by
  svm_peel_accounts run with env
  exact ⟨h_sig_1, h_len_0⟩

example {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {len : UInt64}
    (valid : ValidSerializedInput s input specs len) {a : AccountView}
    (run : (do
      let (n, first, _, _) ← Input.parseIxOnly input
      SolanaM.require (2 ≤ n) Err.notEnoughAccountKeys
      let next ← AccountView.nextCursor first
      pure next) s = .ok a t) :
    a = accPtr input specs 1 := by
  svm_peel_accounts run with valid
  exact ((pure_ok_iff ..).mp run).1
```

### CPI and commit

`svm_peel_cpi` runs SDK buffer preparation symbolically and stops at the first syscall.
It introduces `h_cpi : CpiCallSpec …`, the CPI input `cpi_pre`, and local definitions
`cpi_program`, `cpi_data`, `cpi_metas`, `cpi_infos`, and `cpi_seeds` decoded from that
pre-state. Meta privilege requests and info privileges are separate tables. The
runtime checks authorization on a zero return code. Seed slices retain their
original grouping and byte order. A nonzero code preserves the input state.
Unsigned calls use zero seed arguments to the same syscall.

```lean
#check @CpiCallSpec.extract
#check @CpiCallSpec.programKey_of_header
#check @CpiCallSpec.instructionData_of_header
#check @CpiCallSpec.metas
#check @CpiCallSpec.infos
#check @CpiCallSpec.signerSeeds

example {s t : SvmState} {ip ap al : Ptr} {rc : UInt64}
    (run : sysInvokeSignedC ip ap al 0 0 s = .ok rc t) :
    MemStackOr s t (SymExec.cpiWriteback s ip ap al 0 0) ∧ (rc ≠ 0 → t = s) := by
  svm_peel_cpi run
  exact ⟨h_cpi.frame, h_cpi.failed⟩

def unsignedHandler (input : Ptr) : SolanaM Unit := do
  let (target, _, _, ix, _) ← Input.parseStrict3 input
  let header ← stackAlloc 40
  CPI.writeInstruction header (AccountView.keyPtr target) 0 0 ix.ptr ix.len
  let rc ← sysInvokeSignedC header 0 0 0 0
  SolanaM.require (rc == 0) rc

example {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {s t : SvmState} {curve : IsOffCurvePda}
    {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c m sg ix pid s 41)
    (signed : ∀ key ∈ sg, allowed key ∧ ¬ curve key)
    (run : unsignedHandler ACC_MEM_LO s = .ok () t) :
    ProgramAgaveStep pid unsignedHandler curve pda allowed inbound guard c (commitTx c m sg t) sg := by
  svm_wire_handler run with env
```

Supply custom preparation definitions or registered symbolic step theorems with `using [ … ]`.
Add `closing` with a tactic block to consume protocol-specific evidence, compose further calls,
or prove a stronger postcondition. The original execution is available as `h_entry_run`.
The in-module benchmark checks six account cursors, the account guards, signed CPI target and
data readback, and the committed account lookup under a 15,000-heartbeat limit.
