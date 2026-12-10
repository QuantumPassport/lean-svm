## §34. ConstructiveChainAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.ConstructiveChainAuto`. The module builds multi-transaction
`ProgramAgaveTrace`s from successful handler runs. It replaces the per-proof bundle, readback,
commit and `ChainDataBounded` boilerplate of constructive liveness and exit traces: `slot_basic`,
`slot_rd8`, `slot_disj88`, `agaveStep_of_dispatch_ok`, `bounds_of_cdb`, `cdb_update3` and the
hand-written `WithdrawPost`-style records.

- `AgavePolicy` bundles `isOffCurve`, `isProgPda`, `allowedSigners`, `allowedInboundPdas` and
  `guard`. `P.Step`, `P.Trace` and `P.Signed signers` are the corresponding
  `ProgramAgaveStep`, `ProgramAgaveTrace` and `targetTx` signer premise.
- `ChainTxSetup c metas signers ix progId` holds only input facts: `ChainDataBounded c`,
  `metas.length ≤ MAX_TX_ACCOUNTS`, `ix.size ≤ PACKET_DATA_SIZE` and distinct meta keys.
  Everything else is derived:
  - `S.slots` is the full `TxSlotBundle`. Every `nonDup` is `rfl`.
  - `S.bounds`, `S.valid`, `S.env`, `S.room` and `S.progIdRead` give the serialized-input facts.
  - `S.facts k hk : SlotFacts S.slots k hk` gives the marker, key, owner, lamports, length,
    signer and writable bits, span validity and the data bytes of slot `k`.
  - `S.dataDisjoint`, `S.slotSpanDisjoint`, `S.key_data_disjoint`, `S.slotDisjoint` and
    `S.regions_disjoint` give pairwise separation. `S.regions_disjoint` returns an
    `AccountFrameAuto.DisjointSpans` list.
  - `S.ixByte`, `S.ixWord`, `S.ixTag`, `S.ixTag_ne` and `S.ixLen` read the instruction.
  - `S.acct_eq i key` names a pre-state account by its plain key.
- `SlotFacts` readers: `readU8/16/32/64`, `readPubkey`, `readStruct`, `splAmount`, `splMint`,
  `splOwner` and `splState`. Also `field`, `spanValid`, `keySpan`, `signer_ne`, `writable_ne`
  and `owned`, which are the facts that `svm_fwd` checks.
- `constructive_agave_step S signed run frame writable : StepPost P progId prog S dirty t` takes a
  run `prog ACC_MEM_LO (serializeTx …) = .ok () t` and a frame
  `MemStackOr (serializeTx …) t (dirtyData S.slots dirty)`. It needs no `CommitCoverage`.
  `StepPost` holds the `ProgramAgaveStep`, the `executeChainTxn` equation, the unchanged
  `acctOrEmpty` view of every key outside `dirtyKeys`, and a `SlotReadback` for every dirty slot.
  It also has forms that take a `StepFrame`, an `ExecFramed` or a `TxExecution` certificate.
  The `TxExecution` form accepts any footprint inside the dirty data, such as
  `ConstructiveAuto.transferBalanceWrites`.
- These are derived from `StepPost`:
  - `bounded` gives `ChainDataBounded` of the commit.
  - `shape` keeps owner, executable bit and data length.
  - `lookup` and `lookup_eq` give exact preservation of present or read-only untouched keys.
  - `present`, `data_eq`, `readStruct`, `readU8/32/64`, `readPubkey` and `splAmount` read
    committed dirty slots, named by plain keys.
- `ConstructiveChainTrace P progId prog touched c c'` is a `ProgramAgaveTrace` that carries:
  - `ChainDataBounded c'`,
  - slot monotonicity,
  - `view`: untouched keys keep their `acctOrEmpty` view,
  - `shape` and `present`.

  It composes with `refl`, `trans`, `snoc`, `tick`, `snocTick`, `widen` and `StepPost.chain`.
  `lookup` gives exact preservation and `lookup_some` gives presence and shape.
  `setup` hands the next transaction its `ChainTxSetup`, so size bounds are never re-proved.
  `advanceSlot c slot` moves the clock slot and leaves the accounts unchanged.

`commitTx` creates every absent writable key, so exact `accts` preservation holds for present
accounts or for keys the transaction does not mark writable (`StepPost.lookup_eq`). The `view` field
compares `acctOrEmpty`, which holds for every untouched key.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

#check @ChainTxSetup.slots
#check @ChainTxSetup.facts
#check @ChainTxSetup.env
#check @ChainTxSetup.regions_disjoint
#check @ChainTxSetup.dataDisjoint
#check @ChainTxSetup.key_data_disjoint
#check @ChainTxSetup.ixTag
#check @ChainTxSetup.ixWord
#check @ChainTxSetup.acct_eq
#check @SlotFacts.readU64
#check @SlotFacts.readStruct
#check @SlotFacts.splAmount
#check @SlotFacts.field
#check @constructive_agave_step
#check @constructive_agave_step_of_stepFrame
#check @constructive_agave_step_of_execFramed
#check @constructive_agave_step_of_txExecution
#check @StepPost.bounded
#check @StepPost.lookup
#check @StepPost.lookup_eq
#check @StepPost.readU64
#check @StepPost.chain
#check @ConstructiveChainTrace.trans
#check @ConstructiveChainTrace.snoc
#check @ConstructiveChainTrace.tick
#check @ConstructiveChainTrace.lookup
#check @ConstructiveChainTrace.setup

private def twoMetas (a b : Pubkey) : List TxAccMeta := [⟨a, false⟩, ⟨b, true⟩]

-- One step: validity, environment, per-slot facts and pairwise disjointness of the data regions.
example {c : Chain} {a b pid : Pubkey} {ix : ByteArray} (S : ChainTxSetup c (twoMetas a b) [a] ix pid) :
    S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsSignerOffset) ≠ 0 ∧
      S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      AccountFrameAuto.DisjointSpans ((List.finRange 2).map fun (i : Fin 2) =>
        (AccountView.dataPtr (S.slots.slotPtr i), UInt64.ofNat (S.slots.acct i).data.size)) :=
  ⟨(S.facts 0 (by simp [twoMetas])).signer_ne (List.mem_singleton_self _),
    (S.facts 1 (by simp [twoMetas])).writable_ne (S.metaWritable ⟨1, by simp [twoMetas]⟩ rfl),
    S.regions_disjoint (List.finRange _) (List.nodup_finRange _) _
      (fun _ _ => Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _))⟩
```

### One transaction, then the next

`constructive_agave_step` lifts a run. `StepPost.bounded` makes the next setup directly, and
`StepPost.view` carries untouched accounts into it. Name committed accounts by plain keys (the
readers' `key` argument, closed by `rfl`). Never chain an equation between bundles of two different
chains: the kernel would compare the bundles and unfold `commitTx`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify TxCommitFrame ConstructiveChainAuto

private def twoMetas (a b : Pubkey) : List TxAccMeta := [⟨a, false⟩, ⟨b, true⟩]

example {P : AgavePolicy} {prog : SvmProgram} {c : Chain} {a b other pid : Pubkey} {ix₁ ix₂ : ByteArray}
    {t₁ t₂ : SvmState} (S : ChainTxSetup c (twoMetas a b) [a] ix₁ pid) (signed : P.Signed [a])
    (run₁ : prog ACC_MEM_LO (serializeTx c (twoMetas a b) [a] ix₁ pid) = .ok () t₁)
    (frame₁ : MemStackOr (serializeTx c (twoMetas a b) [a] ix₁ pid) t₁ (dirtyData S.slots [⟨1, by simp [twoMetas]⟩]))
    (packet₂ : ix₂.size ≤ PACKET_DATA_SIZE)
    (run₂ : prog ACC_MEM_LO (serializeTx (commitTx c (twoMetas a b) [a] t₁) (twoMetas a b) [a] ix₂ pid) =
      .ok () t₂)
    (frame₂ : ∀ S₂ : ChainTxSetup (commitTx c (twoMetas a b) [a] t₁) (twoMetas a b) [a] ix₂ pid,
      MemStackOr (serializeTx (commitTx c (twoMetas a b) [a] t₁) (twoMetas a b) [a] ix₂ pid) t₂
        (dirtyData S₂.slots [⟨1, by simp [twoMetas]⟩]))
    {acct : ChainAcct} (hOther : c.accts other = some acct) (out : other ∉ [b, b]) :
    ∃ c₂, ConstructiveChainTrace P pid prog [b, b] c c₂ ∧ c₂.accts other = some acct := by
  have p₁ := constructive_agave_step (P := P) S signed run₁ frame₁ (by svm_slots_writable)
  let S₂ : ChainTxSetup _ (twoMetas a b) [a] ix₂ pid := ⟨p₁.bounded, S.count, packet₂, S.keys⟩
  have p₂ := constructive_agave_step (P := P) S₂ signed run₂ (frame₂ S₂) (by svm_slots_writable)
  have tr := p₁.chain.trans p₂.chain
  exact ⟨_, tr, tr.lookup out hOther⟩
```

### Forward execution from a serialized pre-state

`svm_chain_fwd S using [rules]` first makes `S.slots.sPre` and the instruction slice opaque, then
runs `svm_fwd`. Without this, branch and guard selection unfold `serializeTx`, which ends in a
`whnf` timeout. The `S.facts` readers and `S.ixTag` are stated in the spellings that `svm_fwd`
looks for. Instantiate rules such as `TxForward.fwd_parse6 S.slots _` as hypotheses before the call,
so they are made opaque along with the goal. `svm_fwd` needs a guard of a skipped `if op == w` arm
in the form `¬ (… == w) = true` (from `S.ixTag_ne`).

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify TxCommitFrame ConstructiveChainAuto

private def initProg (input : Ptr) : SolanaM Unit := do
  let (state, _user, ix, _pid) ← Input.parse2 input
  let op ← loadU8 ix.ptr 0
  if op == 7 then storeU64 (AccountView.dataPtr state) 0 42 else SolanaM.fail Err.invalidInstructionData

private def initMetas (user state : Pubkey) : List TxAccMeta := [⟨state, true⟩, ⟨user, false⟩]

example {c : Chain} {user state pid : Pubkey} {ix : ByteArray}
    (S : ChainTxSetup c (initMetas user state) [user] ix pid) (tag : byteArrayRead ix 0 = 7)
    (packet : 1 ≤ ix.size) (size : 8 ≤ (S.slots.acct ⟨0, by simp [initMetas]⟩).data.size) :
    ExecAuto.ExecFramed (initProg ACC_MEM_LO) S.slots.sPre (dirtyData S.slots [⟨0, by simp [initMetas]⟩])
      (fun _ t => t = S.slots.sPre.writeU64 (AccountView.dataPtr (S.slots.slotPtr 0) + 0) 42) := by
  have f := S.facts 0 (by simp [initMetas])
  have g := f.field (off := 0) (w := 8) (by change 0 + 8 ≤ _; omega)
  have op := S.ixTag 0 (by change 0 < _; omega) tag
  have hp := TxForward.fwd_parse2 S.slots (by simp [initMetas])
  unfold initProg
  svm_chain_fwd S using [hp]
```

`ExecFramed` requires the stack pointer to be restored. An arm that issues a CPI produces a
`TxExecution` with the CPI's own footprint. In the self-test SPL arm, the slot pointers are also
made opaque (`generalize S.slots.slotPtr k = aₖ at *`) and the footprint stays exactly
`transferBalanceWrites`. `constructive_agave_step_of_txExecution` then widens that footprint to the
dirty slots with `S.transferWrites_dirty`.

### SPL Token transfers from chain facts

`SplTransferFacts src mint dst mintKey authKey amount decimals` holds the chain-level SPL facts:
owners, sizes, the mint's `initialized` byte and decimals, `state`, mint links, non-native
`is_native`, the source authority, and debit and credit bounds. `S.transferInputs` turns them into
`ConstructiveAuto.TransferInputs` on the serialized pre-state, which is the input of the
`tokenTransferChecked*` forward rules. It needs four distinct slots for source, mint, destination
and authority. Accounts and keys are passed as equations (`S.slots.acct i = srcA`, keys `rfl` by
default), so callers never rewrite inside the bundle. Rewriting `S.slots.acct ⟨2, _⟩` in a goal that
also mentions other slots makes the unifier unfold `commitTx`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

#check @SplTransferFacts
#check @ChainTxSetup.transferInputs
#check @ChainTxSetup.transferWrites_dirty
```

### Composition tactics

`svm_agave_chain [p₁, …, pₙ]` accepts `ConstructiveChainTrace`s and `StepPost`s (`ChainPiece`) and
folds them with `trans`. It closes the goal itself, its `ProgramAgaveTrace`, or a trace over a larger
touched list (the inclusion is closed by `svm_touched_sub`). `svm_slots_writable` closes the
`writable` premise for literal metas.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify ConstructiveChainAuto

example {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {c₀ c₁ c₂ : Chain} {a b : Pubkey}
    {slot : UInt64} (h₁ : ConstructiveChainTrace P progId prog [a] c₀ c₁)
    (h₂ : ConstructiveChainTrace P progId prog [b] c₁ c₂) (hs : c₂.slot.toNat ≤ slot.toNat) :
    ConstructiveChainTrace P progId prog [b, a] c₀ (advanceSlot c₂ slot) := by
  have tick := ConstructiveChainTrace.tick (P := P) (progId := progId) (prog := prog) h₂.bounded hs
  svm_agave_chain [h₁, h₂, tick]

example {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {c₀ c₁ c₂ : Chain} {a b : Pubkey}
    (h₁ : ConstructiveChainTrace P progId prog [a] c₀ c₁)
    (h₂ : ConstructiveChainTrace P progId prog [b] c₁ c₂) : P.Trace progId prog c₀ c₂ := by
  svm_agave_chain [h₁, h₂]
```

### Raw-write frames

Offset-table handlers often end in a nested `writeU8/16/32/64`/`writePubkey` term instead of
`svm_struct` setters. `MemStackOr.write*` and `StepFrame.write*` frame each write. `svm_dirty_frame`
peels a whole chain over the pre-state and closes each footprint with `svm_wall_sub`.
`svm_raw_close` names every inline write chain (`sRaw = s.writeU64 p v`) so that `svm_frame_close`
can read through it. `svm_frame_close` alone rejects inline write chains.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify TxCommitFrame ConstructiveChainAuto

example {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 2) (nd : ∀ i, b.nonDup i = true)
    (size₀ : 16 ≤ (b.acct 0).data.size) (size₁ : 40 ≤ (b.acct 1).data.size) (v : UInt64) (w : UInt8) :
    MemStackOr b.sPre ((b.sPre.writeU64 (b.dataPtr 0 + 8) v).writeU8 (b.dataPtr 1) w)
      (dirtyData b [0, 1]) := by
  have nd₀ := nd 0
  have nd₁ := nd 1
  svm_dirty_frame

example {s : SvmState} {p : Ptr} {v : UInt64} {w : UInt8} (hv : SpanValid p 16) :
    ((s.writeU64 p v).writeU8 (p + 8) w).readU64 p = v := by
  have g := hv.field_noWrap (off := 8) (w := 1) (by decide)
  have g₀ := hv.field_noWrap (off := 0) (w := 8) (by decide)
  simp only [u64_add_0] at g₀
  svm_raw_close

example {s : SvmState} {p q : Ptr} {v : UInt64} {w : UInt8} :
    AccountFrameAuto.StepFrame (fun x => SymExec.WSpan p 8 x ∨ SymExec.WSpan q 1 x) 0 s
      ((s.writeU64 p v).writeU8 q w) := by
  have h₁ := StepFrame.writeU64 s p v
  have h₂ := StepFrame.writeU8 (s.writeU64 p v) q w
  svm_step_compose
```

### Practice notes

- Keep one spelling per pointer: `S.slots.slotPtr k` and `AccountView.dataPtr (S.slots.slotPtr k)`.
  `omega` and `rw` treat abbreviations and `⟨k, _⟩.val` as different atoms.
- State a long handler run as a state equation (`t = s.writeU64 …`) and derive reads afterwards
  with `readU64_writeU64_same'` and `readU64_writeU64_disjoint_span`. Some automatic read closers
  produce terms that the kernel cannot check.
- Split a transaction into a handler-run lemma, a frame lemma and an `entrypoint` lemma. Pass the
  handler run to `svm_chain_fwd … using [hp, run]`. Each declaration then stays inside the default
  heartbeat budget.

### Benchmarks (module self-tests)

- Eight-account setup: validity, environment, all slot facts, pairwise disjointness of all data
  regions and SPL `amount`/`mint`/`owner` readbacks take about 360 heartbeats. The self-test fails
  above 2,500.
- Three-transaction trace (init, guarded update reading the committed magic, classic SPL
  `TransferChecked`) takes about 3,300 heartbeats. The self-test fails above 5,000. Each transaction
  consumes the previous commit. The last step composes the three `StepPost`s with
  `svm_agave_chain [p₁, p₂, p₃]`, keeps a foreign account and carries `ChainDataBounded`.
- The budget covers setup, commit, readback and composition. The three per-transaction handler-run
  lemmas are separate declarations, each under the default heartbeat limit:
  - init: about 6,000 heartbeats,
  - guarded update: about 17,600,
  - SPL transfer: about 44,700.

`Examples/TypedPerpPool.lean` (`ChainShowcase.init_two_pools_trace`) builds a two-transaction
`ProgramAgaveTrace` over the real `entrypoint`:

- `Init` runs on pool A, then `Init` runs on pool B.
- Pool B's preconditions come from the first commit's `view`. The second transaction reads only the
  first one's frame, not its committed data.
- The first pool's header survives the second transaction, and a foreign account is preserved.

A handler-only lemma like `init_handler` needs no dirty-slot footprint. Making the slot pointers
opaque there as well (`generalize S.slots.slotPtr k = aₖ at *`) cut its cost from about 130,000
to about 35,000 heartbeats.
