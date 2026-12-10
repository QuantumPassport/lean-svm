# §35. Signed CPI calls and PDA account initialization

Use `invokeSigned_spec` to recover what a callee actually received, apply its contract, and frame the caller.
Use `createAccount_pda_spec` for a System CreateAccount request with one PDA signer group.
The witnesses are the syscall input state and the proposal returned by the installed handler.

```lean
import LeanSVM.Verify
import Examples.TypedTransferHook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.MathSpecs
```

## Building a call

`MetaEntry` is a caller view with its requested writable and signer bytes, in that order.
`svm_invoke_signed` emits scalar instructions for literal lists of metas and caller infos. The two lists
can have different lengths, orders, and duplicates. Each operand can depend on runtime inputs.
The macro reserves exactly `40 + 16 * metas.length + 56 * infos.length` bytes. Its expansion is
definitionally equal to the list-based `invokeSigned`, so the same proof covers the shipped call.

```lean
example (program market padding : AccountView) (ix : LeanSVM.ByteSlice) (groups : Ptr) :
    (svm_invoke_signed program ix metas [(market, 1, 1)] infos [padding, market] seeds groups 1) =
      invokeSigned 168 program ix [(market, 1, 1)] [padding, market] groups 1 := rfl

#check MetaEntry
#check callArgs
#check marshal
#check invokeSigned
#check invokeSigned_spec
#check CpiInvokeSpec
#check AccountHeader
```

`callArgs` locates the two arrays in the reserved frame. `marshal` writes the caller infos, requested metas,
and instruction header. `invokeSigned_spec` takes an aligned reservation, a proof that both arrays fit,
`StackRoom`, and valid 88-byte caller headers. It returns the actual successful `marshal` equation,
a `CpiInvokeSpec`, a `SignedCpiCallSpec`, and a `StepFrame` from before allocation through writeback.
For compact code at a fixed call site, use the macro. The list form also supports symbolic arities in proofs.

`CpiInvokeSpec.programPtr`, `dataPtr`, and `dataLen` identify the read addresses and length in the decoded
instruction. `metas` and `infos` give the full decoded arrays. `infosEnd` bounds the end of the info array.
`above` preserves preparatory input bytes at or above the caller's original stack pointer.
`handler`, `caller`, and `trace` preserve the handler, caller program ID, and pre-invocation trace.
`wire.programKey` recovers the callee's pubkey from the caller's original program account.

## Resolving keys and reading payloads

`cpiMetaInfo mem inv i` reads meta `i` and searches the caller infos in order for the first equal 32-byte key.
`wire.metaInfo i` rewrites this search to the expected view list. `wire.lookup` moves the comparison to original
caller memory using the account-header bounds. Duplicate keys retain first-match semantics.

`resolveMeta` uses successful runtime privilege checks and an in-bounds meta lookup to produce its resolved
info and a `CpiMetaSpec`. The fields `resolved`, `member`, and `key` identify the lookup, list membership,
and equality of the pubkeys. `writable` proves the resolved info grants requested writability.
`signer` gives caller signer privilege or successful PDA authorization. `CpiMetaSpec.pda` recovers a byte string
from the runtime's validated signer groups and proves its digest and off-curve check for a caller non-signer.
`writeAllowed` and `signAllowed` turn requested privileges into the runtime's effective key-based checks.

`IxField ix off width` checks both that the entire field fits and that the caller slice ends without wrap.
The five read lemmas take the field bounds and a live slice address. They relate the callee's actual payload
to the bytes in the caller's memory, including unaligned scalar fields and zero-length byte slices.

```lean
#check cpiMetaInfo
#check CpiMetaSpec
#check CpiMetaSpec.writeAllowed
#check CpiMetaSpec.signAllowed
#check resolveMeta
#check CpiMetaSpec.pda
#check CpiInvokeSpec.metaInfo
#check CpiInvokeSpec.programKey
#check CpiInvokeSpec.lookup
#check IxField
#check CpiInvokeSpec.readU8
#check CpiInvokeSpec.readU32
#check CpiInvokeSpec.readU64
#check CpiInvokeSpec.readPubkey
#check CpiInvokeSpec.readBytes
```

## Applying a contract and preserving caller accounts

`CpiContract handler Pre Post` quantifies over calls to that handler. Supply the callee proof once.
At each call, establish `Pre` from its wire data. `SignedCpiCallSpec.lift` gives the exact `Post` on the
handler's proposal. `CpiInvokeSpec.lift` uses the original caller's handler contract across marshaling.

`proposal` names the handler's returned memory. `writableByte` is the syscall's exact writeback filter.
`SignedCpiCallSpec` records the syscall `run`, handler `success`, checked `privileges`, appended `trace`,
zero-stack `frame`, and bytewise `writeback`. The latter selects proposed bytes inside the filter and original
bytes elsewhere. This distinction matters for foreign-owned accounts, lamport credits, and reallocations.

```lean
#check CpiContract
#check proposal
#check writableByte
#check SignedCpiCallSpec
#check SignedCpiCallSpec.lift
#check CpiInvokeSpec.lift
#check signedCall_of_run
#check signedCall_of_checked
#check signedCall_of_guard

example {call : CpiCallArgs} {s t : SvmState} {Pre Post}
    (run : CpiStep call 0 s t) (contract : CpiContract s.cpiHandler Pre Post)
    (pre : Pre s.mem (call.inv s)) :
    Post s.mem (proposal call s) (call.inv s) ∧ StepFrame (writableByte call s) 0 s t :=
  let ok := signedCall_of_run run
  ⟨ok.lift contract pre, ok.frame⟩
```

Use `signedCall_of_checked` for a syscall followed by a return-code guard. In a handwritten handler,
`svm_peel_cpi run` exposes the actual syscall. `signedCall_of_guard h_cpi run` consumes its terminal guard.
`metaCons` and `infoCons` reconstruct an array from the individual ABI writer runs and later disjoint scratch writes.
For the SDK's existing `callExternalSigned` and its one-, two-, and three-account wrappers,
`typedExternal_spec` proves both arrays, the successful handler equation, and the full 256-byte frame.
`typedEntries` represents exactly the slots selected by its arity. This SDK wrapper passes zero signer groups.

```lean
#check metaCons
#check infoCons
#check typedEntries
#check typedExternal_spec
#check CpiInvokeSpec.preserve
#check CpiInvokeSpec.frameSlots
#check StepFrame.to_memStackOr
#check TxSlotBundle.slot_unchanged_of_memStackOr
#check TxSlotBundle.commitTx_untouched_of_memStackOr
#check TxCommitAuto.ChainWireEnv.committed
```

`wire.preserve` gives byte-for-byte preservation on a live range disjoint from each decoded write window.
For a serialized transaction, `wire.frameSlots ok b hi cover` gives `MemStackOr s t (b.inDirtySlots dirty)`.
The caller supplies the slot index and serialized data length for each view granted write access.
The engine discharges the account pointers and stack info range and combines preparation with the syscall.
Use the resulting full-slot frame for owner, length, lamport, and data writes. On a `ChainWireEnv`, use
its `slots` as `b` and its `committed` equality with `commitTx_untouched_of_memStackOr` to recover clean keys.
A caller using the exact `StepFrame` can also compose it with earlier and later steps before committing.

## System CreateAccount and signer seeds

`SystemProgram.writeCreateData` emits the 52-byte instruction below. `SystemProgram.createAccount` checks the
System program ID, writes the payload, and requests writable signer privilege for payer and target.

| Byte offset | Width | Value |
| --- | --- | --- |
| 0 | 4 | Little-endian opcode 0 |
| 4 | 8 | Lamports |
| 12 | 8 | Space |
| 20 | 32 | Owner pubkey copied from the caller |

`SeedTable.nil` and `SeedTable.cons` describe an ordered list of live C seed descriptors and backing slices.
`seedBytes` concatenates their bytes. `SeedTable.decoded` identifies the bytes returned by the checked runtime
decoder after scratch writes. `SeedTable.derives` uses the actual group pointer and count when a wrapper wrote
the outer group itself. `SignerGroup` records the pointer range, count and table for a caller-built group.
`SignerGroup.derives` proves the digest and off-curve status from a successful single-group signature.
`seedBytes_key_bump` simplifies the common 32-byte pubkey and one-byte bump suffix.

```lean
#check SeedTable
#check SeedTable.nil
#check SeedTable.cons
#check seedBytes
#check SeedTable.decoded
#check SeedTable.derives
#check seedBytes_key_bump
#check SignerGroup
#check SignerGroup.derives
#check SystemProgram.writeCreateData
#check SystemProgram.createAccount
#check createCall
#check CreateAccountInputs
#check createAccount_pda_spec
#check CreateAccountPdaSpec
#check CreateAccountPdaSpec.wire
#check allocateWithSeeds_pda_spec
#check Examples.TypedTransferHook.validation_allocate_cpi
```

`CreateAccountInputs` collects the 240-byte stack budget, three account-header bounds, live owner range,
distinct payer and target keys, the target's caller non-signer flag, and the signer-group layout.
Distinct keys make meta 1 resolve to the target. The non-signer flag makes success require a PDA signature.
`createCall` computes the syscall arguments from the original stack pointer.

`createAccount_pda_spec` returns the actual handler equation and a `CreateAccountPdaSpec`. Its `program`,
`length`, `opcode`, `amount`, `size`, and `ownerKey` fields identify the request. `targetInfo`, `targetKey`,
and `writable` identify the resolved target and its privileges. `derives` and `offCurve` certify the caller's
seed bytes. `invoked`, `trace`, and `frame` give the successful invocation, appended trace, and full caller frame.
Use `spec.wire.frameSlots spec.invoked b hi cover` to frame the entire CreateAccount operation against a
transaction slot bundle. Only the payer and target need slot witnesses.

```lean
example {s t : SvmState} {system payer target : AccountView} {owner group key bump : Ptr}
    (env : CreateAccountInputs s system payer target owner group [⟨key, 32⟩, ⟨bump, 1⟩])
    (run : SystemProgram.createAccount system payer target 5000 128 owner group s = .ok () t) :
    pdaDerive (pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump]) s.callerProgramId =
      pubkeyToBytes (accKey s target) := by
  obtain ⟨_, _, spec⟩ := createAccount_pda_spec env run
  exact (seedBytes_key_bump s key bump) ▸ spec.derives
```

At this revision the default System handler implements Transfer, Allocate, and Assign. For opcode 0,
supply a handler contract for the account changes your application relies on. The engine checks the request,
PDA, and writeback boundary for any successful handler. Its executable fixture supplies a recording handler
and checks the payer debit, target credit, owner, length, and trace. A separate signed call exercises
a reordered info array with a writable padding account and checks that account's balance after writeback.

`allocateWithSeeds_pda_spec` handles the existing `Token2022.systemAllocateWithSeeds` path used by the hook.
The showcase `Examples.TypedTransferHook.validation_allocate_cpi` derives the validation key from the
`extra-account-metas` bytes, mint pubkey, and bump, and reads the requested configuration size from the traced call.

The engine measures complete, synchronous theorem elaboration for a signed program call and a CreateAccount
PDA-init call. Each benchmark enforces a strict ceiling of 2,500 heartbeats. The namespace audit runs during build.
