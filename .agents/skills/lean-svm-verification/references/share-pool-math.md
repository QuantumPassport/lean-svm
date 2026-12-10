# §38. Virtual-Offset Share-Pool Math (`SharePoolMath`)

`LeanSVM.Verify.SharePoolMath` provides pure-kernel ERC-4626 virtual-offset share pricing,
checked `UInt64` overflow-free bridges, interleaved pool + external-backing trace invariants,
and delayed-exit cooldown receipt theory. Import `LeanSVM.Verify` (or
`LeanSVM.Verify.SharePoolMath`) and open `LeanSVM.Verify.SharePoolMath`.

## Virtual-offset pricing & directed rounding

`PoolConfig` holds `(vShares, vAssets)` (`PoolConfig.standard` = `⟨1, 1⟩`;
`PoolConfig.unoffset` = `⟨0, 0⟩`):

- `mintShares cfg a S A` — floored share mint `⌊a * (S + vShares) / (A + vAssets)⌋`.
- `redeemAssets cfg sh S A` — floored asset payout `⌊sh * (A + vAssets) / (S + vShares)⌋`.
- `burnSharesForAssets cfg a S A` — ceiled shares burned `⌈a * (S + vShares) / (A + vAssets)⌉`.
- `assetsForMintCeil cfg sh S A` — ceiled assets to mint `sh`.

Every rounding favors the pool: deposit-then-redeem yields `≤ a`
(`roundtrip_deposit_withdraw_le`), deposits and both floor/ceil withdrawals preserve the
virtual-share backing ratio `(A + vA) / (S + vS)`, `burnSharesForAssets_le_iff_le_redeemAssets`
gives the exact Galois equivalence, and `first_deposit_donation_bound` /
`virtual_offset_inflation_no_profit` / `dead_shares_inflation_bound` bound donation and
inflation attacks.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @PoolConfig.standard
#check @mintShares
#check @redeemAssets
#check @burnSharesForAssets
#check @roundtrip_deposit_withdraw_le
#check @deposit_preserves_ratio_ge
#check @withdraw_preserves_ratio_ge
#check @ceil_burn_preserves_ratio_ge
#check @burnSharesForAssets_le_iff_le_redeemAssets
#check @first_deposit_donation_bound
#check @virtual_offset_inflation_no_profit
#check @first_deposit_dead_shares_lock
#check @dead_shares_inflation_bound

example (cfg : PoolConfig) (a S A : Nat) :
    redeemAssets cfg (mintShares cfg a S A) (S + mintShares cfg a S A) (A + a) ≤ a :=
  roundtrip_deposit_withdraw_le cfg a S A
```

## `UInt64` checked math bridges

`mintShares64`, `redeemAssets64`, and `burnSharesForAssets64` compose
`TypedMath.checkedAdd64Err` with `TypedMath.mulDivFloor64` and `TypedMath.mulDivCeil64`.
`u64_no_overflow_iff` gives the exact `Nat` refinement and overflow bounds for all three,
while `mulDivFloor64_u64_exact_of_prod_lt` and `mulDivCeil64_u64_exact_of_prod_le` discharge
liveness directly from product bounds.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @mintShares64
#check @redeemAssets64
#check @burnSharesForAssets64
#check @u64_no_overflow_iff
#check @mintShares64_no_overflow_iff
#check @redeemAssets64_no_overflow_iff
#check @burnSharesForAssets64_no_overflow_iff
#check @mintShares64_succeeds
#check @redeemAssets64_succeeds
#check @burnSharesForAssets64_succeeds
#check @mintShares64_roundtrip_redeemAssets64_le
#check @mulDivFloor64_u64_exact_of_prod_lt
#check @mulDivCeil64_u64_exact_of_prod_le
```

## Interleaved `SharePoolTrace`, cash floors & solvency

`PoolState` tracks `{ totalShares, totalAssets }`. `SharePoolStep cfg Ext` models four
transitions: `.deposit`, `.withdraw` (floor or capped payout), `.externalGain` (`Δ ≥ 0`), and
`.externalCashDelta` (arbitrary `Ext st newAssets` external backing update). `SharePoolTrace`
is its reflexive-transitive closure (with `.single` and `.trans`).

- `trace_ratio_monotone`: any trace with non-decreasing `Ext` preserves `RatioLe`.
- `trace_ratio_floor_preserved`: any trace whose `Ext` respects a `num/den` ratio floor
  preserves that floor across arbitrary deposits and withdrawals.
- `late_depositor_cash_floor` / `late_depositor_cash_floor_with_loss_bound`: proves that a
  depositor entering at `s0` recovers at least their proportional cash floor at any later
  `s2` (within 1 atom when share price `≤ 1`, or exact `minted`-slippage floor).
- `pool_solvent_invariant` / `pool_solvent_after_trace` / `receiptPoolBounded_virtual_solvent`:
  sum of claimable redemptions over shares `≤ totalShares` never exceeds real `totalAssets`
  whenever `BackingGeVirtual cfg st` (`totalShares * vA ≤ totalAssets * vS`).
- `PoolLedgerTrace` + `trace_asset_conservation`: exact asset conservation across traces.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @PoolState
#check @SharePoolStep
#check @SharePoolTrace
#check @SharePoolTrace.single
#check @SharePoolTrace.trans
#check @trace_ratio_monotone
#check @trace_ratio_floor_preserved
#check @late_depositor_cash_floor
#check @late_depositor_cash_floor_with_loss_bound
#check @pool_solvent_invariant
#check @pool_solvent_after_trace
#check @receiptPoolBounded_virtual_solvent
#check @PoolLedgerTrace
#check @trace_asset_conservation

example {Ext : PoolState → Nat → Prop}
    (hExt : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (hTr : SharePoolTrace PoolConfig.standard Ext s0 s1) :
    RatioLe PoolConfig.standard s0 s1 :=
  (trace_ratio_monotone hExt (by simp [PoolConfig.standard]) hTr).2
```

## Delayed-exit & cooldown receipt theory (`ExitReceipt`)

`ExitReceipt` tracks `{ shares, startSlot, exitReqSlot, pendingExitShares, minRewardSize }`:

- `onDeposit`: advances `startSlot := max startSlot curSlot` and updates `minRewardSize`
  (`newSh` when previously empty, else `min minRewardSize newSh`).
- `onRequestExit`: requires no pending exit and `0 < reqSh ≤ shares`; locks `exitReqSlot`.
- `onCancelExit`: clears `pendingExitShares` / `exitReqSlot` and advances `startSlot`.
- `onExecuteExit delay`: requires `0 < burnSh ≤ pendingExitShares ≤ shares` and
  `exitReqSlot + delay ≤ curSlot`; shrinks `minRewardSize` on partial exits and clears
  `exitReqSlot` when drained.

`cappedExitPayout` pairs `ExitReceipt` cooldowns with request-time `snapshotExitCap` to cap
post-request upside while passing downside losses through during cooldown (`cappedExitPayout_loss_absorbed`).

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @ExitReceipt
#check @ExitReceipt.inv
#check @ExitReceipt.onDeposit
#check @ExitReceipt.onRequestExit
#check @ExitReceipt.onCancelExit
#check @ExitReceipt.onExecuteExit
#check @ExitReceipt.no_same_slot_sandwich
#check @ExitReceipt.reward_window_capped
#check @ExitReceipt.exit_burn_le_pending
#check @ExitReceipt.receipt_inv_preserved
#check @ExitReceipt.ReceiptTrace.preserves_inv
#check @snapshotExitCap
#check @cappedExitPayout
#check @cappedExitPayout_loss_absorbed

example (delay : Nat) (r r1 r2 : ExitReceipt) (reqSh burnSh slot : Nat)
    (hDelay : 0 < delay)
    (hReq : r.onRequestExit reqSh slot = some r1)
    (hExec : r1.onExecuteExit delay burnSh slot = some r2) : False :=
  (ExitReceipt.no_same_slot_sandwich delay r r1 r2 reqSh burnSh slot slot hDelay hReq hExec).2.2 rfl
```
