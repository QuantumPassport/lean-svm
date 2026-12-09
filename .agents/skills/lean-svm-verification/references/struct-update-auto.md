## §27. StructUpdateAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.StructUpdateAuto`.

- `svm_struct_update` proves record updates and field readback from successful stores, exact state equations,
  and memory frames. It builds constructor congruence from individual field proofs. A hypothesis
  `codec.read s₀ p = pre` lets the goal use Lean record-update syntax with `pre`.
- `svm_pres_close` splits conjunctions and closes their readbacks, `AccMemUnchanged`, `MemStackOr`,
  and `WritesWithin` goals. It reuses the symbolic memory graph across the conjuncts.
- Run `svm_symexec h` first when the context has a successful handler run. The imported step rules cover
  `storeI64`, `memcpy`, `sysMemcpy`, `memset`, `sysMemset`, and `zeroBytes`. Scalar and public-key
  stores use the existing rules for `storeU8/16/32/64` and `storePubkeyAt`.
- Supply `SpanValid` for the relevant account spans and `spansDisjoint` between symbolic accounts.
  The tactics compute disjoint field spans at constant offsets. For an opaque write region, provide
  an `Avoids` hypothesis. For an opaque codec, supply its projection equations with
  `svm_struct_update using [read_field, …]` or `svm_pres_close using [read_field, …]`.
- A copy reads back bytes from its immediate pre-state. Copy readback requires non-wrapping source and
  destination spans. A field must fit inside the copied or cleared bytes to use a bulk readback rule.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.StructUpdateAuto

#check @StructLens
#check @StructLens.after_store
#check @StructLens.preserved
#check @FieldUpdate.u8
#check @FieldUpdate.u16
#check @FieldUpdate.u32
#check @FieldUpdate.u64
#check @FieldUpdate.i64
#check @FieldUpdate.pubkey
#check @codec_preserved
#check @ByteEffect.byte
#check @ByteEffect.frame
#check @memcpy_step
#check @zeroBytes_step
#check @memcpy_writesWithin
#check @zeroBytes_writesWithin

svm_struct CounterRecord where
  | mode : u8 @ 0
  | count : u64 @ 8
  | limit : u64 @ 16

def counterCodec : TypedStructCodec CounterRecord := svm_codec CounterRecord

#check counterCodec

example (p : Ptr) (s₀ s₁ s₂ : SvmState) (pre : CounterRecord) (mode : UInt8) (count : UInt64)
    (hp : SpanValid p 24) (hpre : counterCodec.read s₀ p = pre)
    (h₁ : storeU8 p 0 mode s₀ = .ok () s₁) (h₂ : storeU64 p 8 count s₁ = .ok () s₂) :
    counterCodec.read s₂ p = { pre with mode := mode, count := count } ∧
    (counterCodec.read s₂ p).limit = pre.limit ∧
    MemStackOr s₀ s₂ (inSpan p 24) := by
  svm_pres_close
```
