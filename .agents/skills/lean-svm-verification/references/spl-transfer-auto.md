## §32. SplTransferAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.SplTransferAuto`. Full-coverage specs for classic SPL Token
`TransferChecked` (distinct, self, delegated and native-wSOL sources, signed and unsigned) and Token-2022
TLV extension guards. Code blocks below are `#check`ed with `-DwarningAsError=true`.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.Token2022Specs
open LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
```

### Transfer specs

`SplTransferEffect src dst amt s t` is the post-state of one successful CPI: an exact
`MemStackOr s t (AgaveAuto.transferWrites src dst)` frame plus either a **self-transfer** (same `accKey`;
both balances unchanged) or a **distinct** transfer (`amt ≤ src`, no `dst` overflow, exact debit/credit).

```lean
#check @spl_transfer_checked_full_spec          -- CPI.tokenTransferChecked
#check @spl_transfer_checked_signed_full_spec   -- CPI.tokenTransferCheckedSigned (PDA)
#check @SplTransferEffect.conserves             -- src + dst balance is preserved in every branch
#check @SplTransferEffect.frame                 -- bytes outside the footprint are untouched
```

The theorems also export `SplTransferPrivileges` (`SplSignedPrivileges` for the PDA variant): in the
distinct branch the accounts are writable and the authority signed (or is the exact off-curve PDA).

Hypotheses are `CpiPolicyAgave`, `StackRoom s 376` (`449` signed), `TransferGeometry` (serialized bounds,
like `AgaveAuto.TransferContext` without distinctness), and `slots : accKey src ≠ accKey dst →
spansDisjoint src 253 dst 253` (needed only for the distinct branch). `TransferGeometry.of_context`
converts an `AgaveAuto.TransferContext`.

**svm_symexec.** `step_splTransferChecked` / `step_splTransferCheckedSigned` are registered with
`attribute [scoped svm_symexec_rule]`: `AgaveAuto`'s global rules cover distinct accounts only and the
rule table keeps one rule per head, so these take over **only after** `open LeanSVM.Verify.SplTransferAuto`.

```lean
#check @step_splTransferChecked
#check @step_splTransferCheckedSigned
```

### Handler-level exact effect

`spl_transfer_checked_handler_spec` is stated on `defaultCpiHandler`: each success is `mem' = mem`
(self) or `mem' = splTransferResultMem …` with `SplDistinctEffect`: balances, status bytes
`data[108..121)`, delegate allowance
(`DelegateSpend`: decremented, 36 delegate bytes at `+72` cleared at zero, untouched otherwise), native
wSOL lamports (`u32` at `data+109 ≠ 0`; moved from `src` to `dst`) and the write frame. Distinct runs need
`SplHandlerGeom` (no-wrap and disjointness of the touched spans).

```lean
#check @spl_transfer_checked_handler_spec
#check @splTransferResultMem
#check @SplDistinctEffect
#check @splTransferResultMem_delegateCleared
#check @splTransferResultMem_dstLamports
```

An owner-signed transfer from a delegated account leaves the allowance alone (`¬ DelegateSpend`).

### Token-2022 TLV guards

```lean
#check @findExtensionOffset_zero_absent   -- result 0 on `166 ≤ len` ⇒ no reachable entry of that type
#check @requireNoExtension_spec
#check @token2022_tlv_guard_spec          -- requireSafeAccountTlv: header + 7 rejected account extensions
#check @token2022_mint_tlv_guard_spec     -- requireSafeMintTlv: header + 13 rejected mint extensions
#check @rejectedAccountExtension_named
#check @rejectedMintExtension_named
```

`requireSafeAccountTlv` (owner check stays with the caller's token-program check) requires
`dataLen ≥ 165`, `dataLen = 165 ∨ (dataLen ≥ 166 ∧ dataLen ≠ 355)` and, for `dataLen > 165`, account type
byte `2` at offset 165; it then calls `requireNoExtension` for `ConfidentialTransferAccount (5)`,
`MemoTransfer (8)`, `CpiGuard (11)`, `NonTransferableAccount (13)`, `TransferHookAccount (15)`,
`ConfidentialTransferFeeAmount (17)` and `PausableAccount (27)` (base 165-byte accounts trivially pass).
Its spec states `BASE_ACCOUNT_SIZE < dataLen → TLV_START_OFF ≤ dataLen ∧ dataLen ≠ 355 ∧ accountType = 2
∧ ∀ ty, isRejectedAccountExtension ty = true → ∀ payload, ¬ ExtensionAt …`. Mint rejection reuses
`isRejectedMintExtension` (`TransferFeeConfig (1)`, `PermanentDelegate (12)`, `TransferHook (14)`,
`Pausable (26)`, …). The shape mirrors Percolator's `checkInitializedTokAcc` / `isNativeMint`.

### Native wSOL guards

The runtime model keys on the `u32` at `data+109` (the `is_native` COption tag), so
`requireNonNativeAccount_spec` proves both the `u32` and the byte at `109` are zero.
`requireNotNativeMint_spec` rejects the classic (`So111…12`) and Token-2022 (`9pan9b…jP`) native mints.

```lean
#check @requireNonNativeAccount_spec
#check @requireNotNativeMint_spec
```

### Example

```lean
open LeanSVM.Verify.SplTransferAuto in
example {s t : SvmState} {token src mint dst authority : AccountView} {amt : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (geo : TransferGeometry s token src mint dst authority)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : (do CPI.tokenTransferChecked token src mint dst authority amt decimals; pure ()) s = .ok () t) :
    (splBalance t src).toNat + (splBalance t dst).toNat =
      (splBalance s src).toNat + (splBalance s dst).toNat := by
  svm_symexec run
  exact SplTransferEffect.conserves ‹_›
```

See `Examples/Vault.lean` (`sweepSpl_conserves`, `sweepSpl_self_noop`) and
`Examples/TypedTransferHook.lean` (`executeGuards_sound`).

### Limits

- Token-2022 transfers are rejected by `defaultCpiHandler` (`rc = 1`); the transfer specs are SPL v1 only.
- **Not delivered at state level:** the exact delegate-allowance and native-wSOL lamport bytes. At state
  level only debit/credit/no-op, the `transferWrites` frame and the privileges are exact; delegate and
  lamport effects are exact only at handler level (`spl_transfer_checked_handler_spec`). Lifting them needs
  the `cpiAddrWritable` writeback for `data[64,129)` and the lamport spans through the stack-buffer decode.
- Self-transfers do not export the writable/signer privilege facts that the distinct branch carries.
- `requireSafeAccountTlv` walks the TLV region once per rejected type (seven walks).
