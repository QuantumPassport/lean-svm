/-
  Examples.Issue48Regression
  Build-time regression suite for the `Lower.lean` soundness findings of lean-svm#48.

  Every witness below either compiles under `compileEntrypointCertified` with EXACT
  `SolanaM.runEntry`-matching semantics (checked against `evalIRProg` of the certified optimized
  program on a grid of inputs) or is rejected with a specific, clear compiler error. A silent
  `--certify` pass with mismatching sBPF fails the build.

  1. [HIGH] Tail-call hijack across inlined mutual recursion (`probeRecScalarHijack`,
     `probeGuardHijack`): a self tail call reached from a NON-tail inlined helper must not jump
     to the enclosing loop block (dropping the helper's continuation, e.g. a `SolanaM.fail`).
  2. [MEDIUM-HIGH] Stack-frame escape guard bypasses: (A) phi-merged stack pointer
     (`probeStackLeak`), (B) laundering through `sysMemcpy` (`probeAutoLeakMemcpy`),
     (C) writes through caller out-pointers from `SolanaM Unit` helpers (`probeUnitOutPtrLeak`),
     (D) mutually recursive `@[noinline]` helpers (`probeMutStackEscape`), and (E) laundering
     through neighbouring (contiguous) allocations (`probeAdjLeak`, `probeDynAdjLeak`,
     `probeCpyAdjLeak`, `probeAutoAdjLeak`).
  3. [LOW-MEDIUM] Silent deletion of `.err` recovery branches on trapping hardware syscalls
     (`probeSysShaCatch`, `probeSysGetClockCatch`, `probeSysMemcpyCatch`, `probeHelperCatch`,
     `probeArgCatch`).

  Positive controls check that legitimate patterns still compile with exact semantics:
  tail-recursive loops calling non-recursive helpers, `@[noinline]` helpers building
  pointer-holding scratch structures in their own frame (CPI/`sol_sha256` descriptor style),
  scalar writes through caller out-pointers, and standard `do`-notation syscall error
  propagation (including the `SolanaM.runEntry` entrypoint shape).
-/
import LeanSVM

open LeanSVM

namespace Examples.Issue48Regression

/-! ### 1. Tail-call hijack across inlined mutual recursion -/

mutual
partial def recScalarOuter (n m : UInt64) : UInt64 :=
  if n == 0 then m
  else if m == 0 then recScalarOuter (n - 1) m
  else recScalarInner n + 1

partial def recScalarInner (n : UInt64) : UInt64 :=
  recScalarOuter (n - 1) 0
end

def probeRecScalarHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  let res := recScalarOuter n m
  if res == 0 then SolanaM.fail 77 else pure ()

mutual
partial def guardOuter (n m : UInt64) : SolanaM Unit := do
  if n == 0 then
    if m == 0 then pure () else SolanaM.fail 77
  else if m == 0 then
    guardOuter (n - 1) m
  else
    guardInner n
    SolanaM.fail 99

partial def guardInner (n : UInt64) : SolanaM Unit :=
  guardOuter (n - 1) 0
end

def probeGuardHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  guardOuter n m

/-! ### 2. Stack-frame escape guard bypasses -/

/-- (A) Stack pointer merged through a CFG join (block parameter), stored and reloaded. -/
@[noinline]
def helperStackViaJp (c : UInt64) : SolanaM Ptr := do
  let slot ← stackAlloc 16
  let a ← stackAlloc 8
  storeU64 a 0 c
  let s : Ptr := if c == 0 then slot else slot + 8
  storeU64 s 0 a
  let q ← loadU64 s 0
  pure q

def probeStackLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← helperStackViaJp x
  let p2 ← helperStackViaJp (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (B) Stack pointer laundered through `sysMemcpy` (no `@[noinline]`: auto-outline candidate). -/
def autoHelperLeakMemcpy (c : UInt64) : SolanaM UInt64 := do
  let slot ← stackAlloc 8
  let tmp ← stackAlloc 8
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 tmp 0 a
  memcpy slot tmp 8
  let q ← loadU64 slot 0
  let r1 := q + 1
  let r2 := r1 - 1
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoLeakMemcpy (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← autoHelperLeakMemcpy x
  let p2 ← autoHelperLeakMemcpy (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 77 else pure ()

/-- (C) `SolanaM Unit` helper writing its own stack pointer through a caller out-pointer. -/
def autoHelperUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  let t4 := t3 + 2
  let t5 := t4 - 1
  if t5 == 999999 then SolanaM.fail 55 else pure ()
  storeU64 outPtr 0 a

def probeUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  let out2 ← stackAlloc 8
  autoHelperUnitOutPtr out1 x
  autoHelperUnitOutPtr out2 (x + 1)
  let p1 ← loadU64 out1 0
  let p2 ← loadU64 out2 0
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (C') Same leak, but forced outlined via `@[noinline]`: must be rejected. -/
@[noinline]
def noinlineUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 outPtr 0 a

def probeNoinlineUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  noinlineUnitOutPtr out1 x
  let p1 ← loadU64 out1 0
  let v1 ← loadU64 p1 0
  if v1 == x then pure () else SolanaM.fail 3

-- (D) Mutually recursive `@[noinline]` helpers passing a stack pointer into an in-progress one.
mutual
@[noinline] partial def mutEscA (p : Ptr) (n : UInt64) : SolanaM Ptr := do
  if n == 0 then pure p
  else mutEscB (n - 1)

@[noinline] partial def mutEscB (n : UInt64) : SolanaM Ptr := do
  let buf ← stackAlloc 32
  storeU64 buf 0 (n + 100)
  mutEscA buf n
end

def probeMutStackEscape (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let p1 ← mutEscA 0 n
  let p2 ← mutEscA 0 (n + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (E1) Laundering through a NEIGHBOURING allocation: stack allocations are contiguous, so
    `b + 8` is `a`. The pointer stored through `b + 8` is read back through `a`. -/
@[noinline] def adjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  loadU64 a 0

def probeAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← adjLeak v
  let p2 ← adjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E2) Same, with a dynamic (input-controlled) offset from the neighbour. -/
@[noinline] def dynAdjLeak (c k : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 (b + k) 0 x
  loadU64 a 0

def probeDynAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let k ← loadU64 input 8
  let p1 ← dynAdjLeak v k
  let p2 ← dynAdjLeak (v + 1) k
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E3) `sysMemcpy` overrun: copying 16 bytes from an 8-byte buffer also copies the pointer
    stored in its neighbour. -/
@[noinline] def cpyAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let holder ← stackAlloc 8
  let src ← stackAlloc 8
  let dst ← stackAlloc 16
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 holder 0 x
  storeU64 src 0 c
  memcpy dst src 16
  loadU64 dst 8

def probeCpyAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← cpyAdjLeak v
  let p2 ← cpyAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E4) Non-`@[noinline]` neighbour laundering (auto-outline candidate): exact or rejected. -/
def autoAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  let q ← loadU64 a 0
  let r1 := q + 3
  let r2 := r1 - 3
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← autoAdjLeak v
  let p2 ← autoAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-! ### 3. `.err` recovery on trapping hardware syscalls -/

def probeSysShaCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match sysSha256 0 1 0 s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

def probeSysGetClockCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysGetClock input s with
  | .ok _ s' => .err 6 s'
  | .err _ s' => .ok () s'

def probeSysMemcpyCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysMemcpy input (input + 1) 8 s with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Standard propagation inside a helper, recovery in its caller (transitive case). -/
def hashBad : SolanaM UInt64 := do
  let rc ← sysSha256 0 1 0
  pure (rc + 1)

def probeHelperCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match hashBad s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

/-- Outlined helper recovering from `.err` of its `SvmStep` ARGUMENT: first outlined through a
    harmless call, then handed a trapping syscall result (must still be caught). -/
@[noinline] def recoverStep (r : SvmStep Unit) : SvmStep Unit :=
  match r with
  | .err _ s => .ok () s
  | ok => ok

def probeArgCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match recoverStep (.ok () s) with
  | .err c s1 => .err c s1
  | .ok _ s1 => recoverStep (sysMemcpy 8 9 8 s1)

/-! ### Positive controls -/

/-- Non-recursive helper inlined in NON-tail position inside a tail-recursive loop. -/
def mixStep (x : UInt64) : UInt64 := (x * x) ^^^ (x + 7)

partial def mixLoop (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else mixLoop (n - 1) (acc + mixStep n)

def ctrlLoopNonTailHelper (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r := mixLoop (n &&& 15) 1
  if r % 2 == 0 then SolanaM.fail 8 else pure ()

/-- `@[noinline]` helper building a pointer-holding scratch structure in ITS OWN frame
    (`sol_sha256` slice descriptor pointing at another local buffer, CPI-builder style) and
    returning only scalar data: must stay outlined and certified. -/
@[noinline]
def frameLocalDescriptorHash (seed : UInt64) : SolanaM UInt64 := do
  let data ← stackAlloc 16
  storeU64 data 0 seed
  storeU64 data 8 (seed + 1)
  let desc ← stackAlloc 16
  storeU64 desc 0 data
  storeU64 desc 8 16
  let out ← stackAlloc 32
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  loadU64 out 0

def ctrlFrameLocalDescriptor (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let h1 ← frameLocalDescriptorHash x
  let h2 ← frameLocalDescriptorHash x
  if h1 == h2 then pure () else SolanaM.fail 9

/-- `@[noinline]` `SolanaM Unit` helper writing SCALARS through a caller out-pointer. -/
@[noinline]
def writeScalarOut (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 8
  storeU64 tmp 0 (c * 3)
  let v ← loadU64 tmp 0
  storeU64 outPtr 0 (v + 1)

def ctrlScalarOutPtr (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 8
  writeScalarOut out x
  let v ← loadU64 out 0
  if v == x * 3 + 1 then pure () else SolanaM.fail 10

/-- Standard `do`-notation syscall error propagation (`let rc ← sysGetClock buf`). -/
def ctrlStdSysBind (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let slot ← loadU64 buf 0
  if slot == 12345678 then SolanaM.fail 11 else pure ()

def ctrlInner (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 32
  let desc ← stackAlloc 16
  storeU64 desc 0 input
  storeU64 desc 8 8
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  if x == 0 then SolanaM.fail 12 else pure ()

/-- `SolanaM.runEntry` entrypoint shape (`.err code st ↦ (code, st)` at the entry exit). -/
def ctrlRunEntry (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (ctrlInner input) s

/-! ### Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs

private def inputBase : UInt64 := 0x400000000

private def inputMem (inBuf : ByteArray) : UInt64 → UInt8 := fun a =>
  if inputBase ≤ a && a.toNat < inputBase.toNat + inBuf.size then
    inBuf.get! (a.toNat - inputBase.toNat)
  else 0

private def u64le (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8

private def mkInput (a b : UInt64) : ByteArray := ByteArray.mk (u64le a ++ u64le b).toArray

private def leanRc (fn : Ptr → SolanaM Unit) (inBuf : ByteArray) : UInt64 :=
  (SolanaM.runEntry (fn inputBase) { SvmState.empty with mem := inputMem inBuf }).1

private def irRc (res : CertifiedCompileResult) (inBuf : ByteArray) : Option UInt64 :=
  let s0 : SvmState := { SvmState.empty with mem := inputMem inBuf }
  match evalIRProg res.optProg solanaSyscallSem 100000 inputBase (inputMem inBuf) 0x200001000 0 s0.toMeta with
  | .halted rv _ _ => some rv
  | .stuck => none

private def grid : List ByteArray :=
  [mkInput 0 0, mkInput 1 0, mkInput 0 5, mkInput 1 5, mkInput 2 1, mkInput 3 3, mkInput 7 2,
   mkInput 42 0, mkInput 998 1, mkInput 999 0]

private def mentions (msg frag : String) : Bool := (msg.splitOn frag).length > 1

/-- The entrypoint must be rejected with an error mentioning `frag`. -/
private def expectReject (env : Environment) (nm : Name) (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ => throwError s!"lean-svm#48 REGRESSION: `{nm}` passed --certify but must be rejected ({frag})"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"

/-- The entrypoint must certify and agree with `SolanaM.runEntry` on every grid input. -/
private def expectExact (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `{nm}` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := leanRc fn inBuf
      match irRc res inBuf with
      | some got =>
        unless got == want do
          throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR returned {got} but SolanaM.runEntry returned {want}"
      | none => throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR got stuck (SolanaM.runEntry returned {want})"

/-- Either rejected with `frag` OR exact (fail-closed or correct, never silently wrong). -/
private def expectExactOrReject (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit)
    (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"
  | .ok _ => expectExact env nm fn

run_cmd do
  let env ← getEnv
  -- 1. Tail-call hijack: exact semantics or a clean recursion rejection.
  expectExactOrReject env ``probeRecScalarHijack probeRecScalarHijack "recursive call to"
  expectExactOrReject env ``probeGuardHijack probeGuardHijack "recursive call to"
  -- 2. Stack-frame escape guard (A)-(D).
  expectReject env ``probeStackLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoLeakMemcpy probeAutoLeakMemcpy "stackAlloc-derived pointer"
  expectExactOrReject env ``probeUnitOutPtrLeak probeUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeNoinlineUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeMutStackEscape "stackAlloc-derived pointer"
  -- (E) Neighbour-allocation laundering (contiguous stack allocations).
  expectReject env ``probeAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeDynAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeCpyAdjLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoAdjLeak probeAutoAdjLeak "stackAlloc-derived pointer"
  -- 3. Trapping-syscall `.err` recovery must fail closed (directly and through a helper).
  expectReject env ``probeSysShaCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysGetClockCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysMemcpyCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeHelperCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeArgCatch "unsupported recovery from a hardware syscall error"
  -- Positive controls.
  expectExact env ``ctrlLoopNonTailHelper ctrlLoopNonTailHelper
  expectExact env ``ctrlFrameLocalDescriptor ctrlFrameLocalDescriptor
  expectExact env ``ctrlScalarOutPtr ctrlScalarOutPtr
  expectExact env ``ctrlStdSysBind ctrlStdSysBind
  match compileEntrypointCertified env ``ctrlRunEntry with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := (ctrlRunEntry inputBase { SvmState.empty with mem := inputMem inBuf }).1
      unless irRc res inBuf == some want do
        throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` IR result {irRc res inBuf} ≠ runEntry {want}"
  -- The `@[noinline]` frame-local descriptor helper must actually stay outlined.
  match compileEntrypointCertified env ``ctrlFrameLocalDescriptor with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "lean-svm#48 REGRESSION: `frameLocalDescriptorHash` (@[noinline]) was not outlined"
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlFrameLocalDescriptor`: {e}"

end Checks

end Examples.Issue48Regression
