## §36. Straight-line handler proofs with HandlerStepAuto

Use `svm_peel_body run` on a successful `SolanaM` execution after the account prefix.
Unfold the handler definition at `run` to expose its body. The tactic consumes recognized
actions until it reaches a return, a control-flow join, a loop, a CPI, or an unknown action.
At a boundary, `run` names the residual execution from the last framed state. At a return,
`hpost` relates the final states and `hret` records the returned value when informative.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerStepAuto MathSpecs AccountFrameAuto

example (p delta result : UInt64) (s post : SvmState) (room : StackRoom s 32)
    (run : (do
      let old ← loadU64 p 0
      SolanaM.require (delta != 0) Err.invalidArgument
      let total ← checkedAdd64 old delta
      storeU64 p 0 total
      pure total) s = .ok result post) :
    delta ≠ 0 ∧ result.toNat = (s.readU64 (p + 0)).toNat + delta.toNat ∧
    StackRoom post 32 ∧ MemStackOr s post (SymExec.WSpan (p + 0) 8) := by
  svm_peel_body run using room with writes
  exact ⟨hreq, hret ▸ hadd_1, hroom, hmem⟩
```

### Facts and frames

| Action in this SDK | Evidence after peeling |
|---|---|
| `SolanaM.require` on a Boolean, `UInt8` or `UInt64` equality, or a decided proposition | `hreq` gives the guard. |
| `requireKeyEq`, typed pubkey guards | `hkey` records key equality (`require_eq`) or inequality (`require_ne`) read in the current state. |
| `unless p do fail e`, one-armed `if p then fail e` | `hguard` gives `p` or `¬p`. |
| `loadU8/U16/U32/U64`, `ConstructiveAuto.loadI64`, `loadPubkeyAt` | The continuation receives the exact read. |
| `AccountView.lamports`, `AccountView.dataLen` | The continuation receives the corresponding header word. |
| `loadPubkeyAt a ABI.accKeyOffset` and `loadPubkeyAt a ABI.accOwnerOffset` | Reads the account key or owner. |
| `S.get_f` | Substitutes `(S.read s base).f`. |
| Scalar stores, `StructUpdateAuto.storeI64`, `storePubkeyAt` | Exact state equation and wrap-aware byte footprint. |
| `S.set_f` | Also produces `hupdate` with the record update when `SpanValid base S.size` is available. |
| `checkedAdd64`, `checkedSub64`, `checkedMul64` and typed error wrappers | Bound, natural result, machine value. |
| `HandlerStepAuto.checkedDiv64` | Nonzero divisor and exact natural quotient. |
| `mulDivFloor64`, `mulDivCeil64`, underlying `Math` operations | Positive divisor, quotient and 8-byte stack budget. |
| `memset`, `memcpy`, `sysMemset`, `sysMemcpy` | `hbytes` gives `ByteEffect`, including conditional byte readback. |
| `stackAlloc`, `getClockSlot` | Aligned allocation or current slot, intermediate state and stack cost. |

`svm_step_one run` consumes one action. Use `with writes` on successive calls to extend
the same `AccountFrameAuto.StepFrame`. A supplied accumulator must end at the current state.
The default accumulator is `hframe`. Reads and guards carry the state forward at zero cost.
Stores contribute `SymExec.WSpan`, which accounts for address wraparound. The frame
for a prefix ends immediately before the residual action.

The tactic finds a local `StackRoom` or accepts `using room`. For budget `n` and step cost
`k`, the next state has room `n - k`. With room at the start of the frame, `hmem` gives
the corresponding `MemStackOr`. Stack-sensitive primitives need a lower bound on the current
pointer. For example, the floor and ceiling rules need 8 bytes, and the clock rule needs
a pointer of at least 41 for its 40-byte scratch buffer. An unproved bound becomes a side goal.

### Register a project helper

Attach `@[svm_step_spec]` to a theorem whose last premise is a successful bind.
Use an arbitrary continuation and end the conclusion with its execution at the original result
and final state. Intermediate witnesses go in leading existentials and facts in right-associated
conjunctions. For a state change, include a `StepFrame` from the input to the continuation state.
Lean's local and scoped attributes can restrict a rule to a section or namespace.

```lean
namespace Fees

def checkLimit (amount limit : UInt64) : SolanaM Unit :=
  SolanaM.require (amount ≤ limit) Err.invalidArgument

@[svm_step_spec] theorem step_checkLimit {amount limit : UInt64} {s t : SvmState}
    {α : Type} {r : α} {k : Unit → SolanaM α}
    (run : (checkLimit amount limit >>= k) s = .ok r t) :
    amount ≤ limit ∧ k () s = .ok r t := by
  obtain ⟨ok, next⟩ := SymExec.step_require run
  exact ⟨of_decide_eq_true ok, next⟩

example {amount limit : UInt64} {s t : SvmState} {tail : SolanaM Unit}
    (run : (do checkLimit amount limit; tail) s = .ok () t) :
    amount ≤ limit ∧ tail s = .ok () t := by
  svm_step_one run
  exact ⟨hstep, run⟩

end Fees

#check @HandlerStepAuto.step_guard
#check @HandlerStepAuto.step_get
#check @HandlerStepAuto.step_checkedDiv64
#check @HandlerStepAuto.step_memcpy
#check @HandlerStepAuto.remainingRoom
#check @AccountFrameAuto.StepFrame.to_memStackOr
#check @HandlerStepAuto.SelfTest.update_spec
```

The 15-action benchmark checks the arithmetic result, both updated record fields, remaining
stack room and the two-field footprint. Its 2,500-heartbeat gate covers the entire proof script.
`Examples.TypedVault.processWithdraw_body` applies the same tactic to the certified withdrawal
handler with arbitrary account pointers.
