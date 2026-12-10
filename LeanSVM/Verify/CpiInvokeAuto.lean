import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Token2022

/-! Verification of the C ABI at the boundary between a caller and a CPI handler. -/

namespace LeanSVM.Verify.CpiInvokeAuto

open LeanSVM AccountFrameAuto MathSpecs DispatchAuto

abbrev MetaEntry := AccountView × UInt8 × UInt8

/-- Meta indices index the instruction. Each key selects the first matching caller info. -/
def cpiMetaInfo (mem : Ptr → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?.bind fun m => resolveCpiInfo mem inv m.pubkeyPtr

/-- The caller info and the two privilege checks for an instruction meta. -/
structure CpiMetaSpec (mem : Ptr → UInt8) (inv : CpiInvocation) (i : Nat)
    (m : CpiAccountMeta) (info : CpiAccountInfo) : Prop where
  resolved : cpiMetaInfo mem inv i = some info
  member : info ∈ inv.infos
  key : memReadPubkey mem info.keyPtr = memReadPubkey mem m.pubkeyPtr
  writable : m.isWritable = true → info.isWritable = true
  signer : m.isSigner = true → info.isSigner = true ∨
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true
  writeAllowed : m.isWritable = true → cpiMetaAllowsWrite mem inv info = true
  signAllowed : m.isSigner = true → cpiMetaAllowsSign mem inv info = true

theorem resolveMeta {mem : Ptr → UInt8} {inv : CpiInvocation} {i : Nat} {m : CpiAccountMeta}
    (valid : cpiPrivilegesValid mem inv = true)
    (atIndex : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]? = some m) :
    ∃ info, cpiMetaInfo mem inv i = some info ∧ CpiMetaSpec mem inv i m info := by
  obtain ⟨_, _, _, nonnull, infos, resolved, priv⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp valid
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  have hr : i < infos.length := by
    rwa [resolveCpiInfos_length resolved, ← decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat]
  have found := resolveCpiInfos_getElem resolved hi hr
  have rights := priv i hi hr
  rw [eq] at found rights
  have lookup : cpiMetaInfo mem inv i = some infos[i] := by rw [cpiMetaInfo, atIndex]; exact found
  obtain ⟨member, key⟩ := cpi_find_some_mem_and_key _ _ _ _ found
  have writable (w : m.isWritable = true) : infos[i].isWritable = true := by
    simpa only [w, Bool.not_true, Bool.false_or] using rights.1
  have auth (sg : m.isSigner = true) : (infos[i].isSigner ||
      cpiSignedBySeeds mem inv.callerProgramId infos[i].keyPtr inv.seedsPtr inv.seedsLen) = true := by
    simpa only [sg, Bool.not_true, Bool.false_or] using rights.2
  have len : inv.metasLen ≠ 0 := by
    intro hz
    rw [decodeCpiMetas_length, hz] at hi
    exact Nat.not_lt_zero _ hi
  have l := beq_false_of_ne len
  have p := beq_false_of_ne (nonnull len)
  have same := (memEq32_iff_memReadPubkey ..).mpr key
  refine ⟨_, lookup, lookup, member, key, writable, fun sg => by simpa only [Bool.or_eq_true] using auth sg, ?_, ?_⟩
  · intro w
    apply cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv i
    simp only [cpiCalleeIsWritable, writable w, l, p, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, atIndex, w, same, Bool.and_self]
  · intro sg
    apply cpiCalleeIsSigner_implies_cpiMetaAllowsSign mem inv i
    simp only [cpiCalleeIsSigner, l, p, Bool.false_or, Bool.false_eq_true, ↓reduceIte, atIndex, sg,
      same, auth sg, Bool.and_self]

/-- The successful proposal is deterministic, even for an opaque external program. -/
abbrev proposal (call : CpiCallArgs) (s : SvmState) := (s.cpiHandler s.mem (call.inv s)).2

def writableByte (call : CpiCallArgs) (s : SvmState) (p : Ptr) : Prop :=
  cpiAddrWritable s.mem (proposal call s) (call.inv s) p = true

/-- A contract on the actual handler input and its proposed bytes. -/
def CpiContract (handler : VerifyCpiHandler) (Pre : (Ptr → UInt8) → CpiInvocation → Prop)
    (Post : (Ptr → UInt8) → (Ptr → UInt8) → CpiInvocation → Prop) : Prop :=
  ∀ mem inv next, handler mem inv = (0, next) → Pre mem inv → Post mem next inv

structure SignedCpiCallSpec (call : CpiCallArgs) (s t : SvmState) : Prop where
  run : CpiStep call 0 s t
  success : s.cpiHandler s.mem (call.inv s) = (0, proposal call s)
  privileges : cpiPrivilegesValid s.mem (call.inv s) = true
  writeback : ∀ p, t.mem p =
    if cpiAddrWritable s.mem (proposal call s) (call.inv s) p then proposal call s p else s.mem p
  frame : StepFrame (writableByte call s) 0 s t
  trace : t.cpiTrace = s.cpiTrace ++ [call.inv s]

theorem signedCall_of_run {call : CpiCallArgs} {s t : SvmState} (run : CpiStep call 0 s t) :
    SignedCpiCallSpec call s t := by
  obtain ⟨_, _, valid, next, ok, sp, _, _, slot, commit⟩ := sysInvokeSignedC_ok0_elim
    call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s t run
  have proposed : proposal call s = next := congrArg Prod.snd ok
  change s.cpiHandler s.mem (call.inv s) = (0, next) at ok
  change ∀ p, t.mem p = if cpiAddrWritable s.mem next (call.inv s) p then next p else s.mem p at commit
  rw [← proposed] at ok commit
  refine ⟨run, ok, valid, commit, ⟨?_, ?_, slot⟩, run.cpiTrace_spec.1 rfl⟩
  · intro p outside
    exact (commit p).trans (ite_eq_right fun hw => outside (Or.inr hw))
  · unfold StackStep
    rw [sp]
    exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem SignedCpiCallSpec.lift {call : CpiCallArgs} {s t : SvmState} {Pre Post}
    (h : SignedCpiCallSpec call s t) (contract : CpiContract s.cpiHandler Pre Post)
    (pre : Pre s.mem (call.inv s)) : Post s.mem (proposal call s) (call.inv s) :=
  contract _ _ _ h.success pre

/-- Every escalated signer identifies a validated group in the actual signer array. -/
theorem CpiMetaSpec.pda {s : SvmState} {call : CpiCallArgs} {i m info}
    (entry : CpiMetaSpec s.mem (call.inv s) i m info) (sg : m.isSigner = true) (ns : info.isSigner = false) :
    ∃ bytes ∈ CpiCallSpec.decodedSignerSeeds call s,
      pdaDerive bytes s.callerProgramId = pubkeyToBytes (readPubkey s info.keyPtr) ∧
      Ed25519.isOffCurveBytes (pdaDerive bytes s.callerProgramId) = true := by
  have valid := (entry.signer sg).resolve_left (by rw [ns]; decide)
  rw [CpiCallSpec.signedBySeeds_eq_any_decoded] at valid
  obtain ⟨bytes, member, checks⟩ := List.any_eq_true.mp valid
  simp only [Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨digest, curve⟩ := checks
  exact ⟨bytes, member, digest.trans (memReadBytes_32_eq_pubkeyToBytes ..), curve⟩

/-- Layout shared by the list builder and the call-site proofs. -/
def callArgs (buf : Ptr) (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) : CpiCallArgs :=
  ⟨buf, buf + UInt64.ofNat (40 + 16 * entries.length), UInt64.ofNat views.length, groups, count⟩

/-- Write caller infos first so all flags and lengths come from the caller's original headers. -/
def marshal (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) : SolanaM Unit := do
  writeInfosList call.infosPtr views
  writeMetasList (call.ixPtr + 40) entries
  CPI.writeInstruction call.ixPtr program.keyPtr (call.ixPtr + 40) (UInt64.ofNat entries.length) ix.ptr ix.len

/-- Reserve a fixed stack frame for the two independent arrays and the 40-byte header. -/
@[inline] def invokeSigned (reserve : UInt64) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc reserve
  let call := callArgs buf entries views groups count
  marshal call program ix entries views
  let rc ← sysInvokeSignedC buf call.infosPtr call.infosLen groups count
  SolanaM.require (rc == 0) rc

/-- Specialize the marshaler to literal account lists for the scalar sBPF backend.
The generated action is definitionally equal to `invokeSigned` with the exact reservation. -/
syntax "svm_invoke_signed " term:arg term:arg &" metas " "[" ("(" term "," term "," term ")"),* "]"
  &" infos " "[" term,* "]" &" seeds " term:arg term:arg : term

open Lean in
macro_rules
  | `(svm_invoke_signed $prog $ix metas [$[($acc, $wr, $sg)],*] infos [$views,*] seeds $groups $count) => do
    let nm := acc.size
    let nv := views.getElems.size
    let natLit := fun n => (⟨Syntax.mkNumLit (toString n)⟩ : Term)
    let mut infoWrites := #[]
    let mut ip ← `(infos)
    for view in views.getElems do
      infoWrites := infoWrites.push (← `(CPI.writeAccountInfo $ip $view))
      ip ← `($ip + 56)
    let mut metaWrites := #[]
    let mut mp ← `(metasPtr)
    for a in acc, w in wr, signer in sg do
      metaWrites := metaWrites.push (← `(CPI.writeMeta $mp $a $w $signer))
      mp ← `($mp + 16)
    let mut infosAction ← `(pure ())
    for write in infoWrites.reverse do infosAction ← `($write >>= fun _ => $infosAction)
    let mut metasAction ← `(pure ())
    for write in metaWrites.reverse do metasAction ← `($write >>= fun _ => $metasAction)
    `(do
      let buf ← stackAlloc $(natLit (40 + 16 * nm + 56 * nv))
      let infos := buf + $(natLit (40 + 16 * nm))
      let metasPtr := buf + 40
      let payload : ByteSlice := $ix
      (do
        ($infosAction)
        ($metasAction)
        CPI.writeInstruction buf (AccountView.keyPtr $prog) metasPtr $(natLit nm) payload.ptr payload.len)
      let rc ← sysInvokeSignedC buf infos $(natLit nv) $groups $count
      SolanaM.require (rc == 0) rc)

/-- The original values, the marshalled instruction, and the stack boundary for untouched input bytes. -/
structure CpiInvokeSpec (s u : SvmState) (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) : Prop where
  programPtr : (call.inv u).progKeyPtr = program.keyPtr
  dataPtr : (call.inv u).dataPtr = ix.ptr
  dataLen : (call.inv u).dataLen = ix.len
  metas : decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat = expectedCpiMetasList entries
  infos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views
  infosEnd : call.infosPtr.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat
  above : ∀ p, s.stackSp.toNat ≤ p.toNat → u.mem p = s.mem p
  handler : u.cpiHandler = s.cpiHandler
  caller : u.callerProgramId = s.callerProgramId
  trace : u.cpiTrace = s.cpiTrace

private theorem metas_trace (p : Ptr) (es : List MetaEntry) : PreservesCpiTrace (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact PreservesCpiTrace.pure ()
  | cons e es ih =>
    exact PreservesCpiTrace.bind (fun _ _ _ run => by cases run; rfl) fun _ => ih (p + 16)

private theorem infos_trace (p : Ptr) (as : List AccountView) : PreservesCpiTrace (writeInfosList p as) := by
  induction as generalizing p with
  | nil => exact PreservesCpiTrace.pure ()
  | cons a as ih =>
    exact PreservesCpiTrace.bind (fun _ _ _ run => by cases run; rfl) fun _ => ih (p + 56)

private theorem infos_stack (s : SvmState) (buf p : Ptr) (views : List AccountView) :
    expectedCpiInfosList { s with stackSp := buf } p views = expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => rfl
  | cons a rest ih => exact congrArg (expectedCpiInfo s p a :: ·) (ih (p + 56))

private theorem marshal_spec {s u : SvmState} {buf groups count : Ptr}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (top : buf.toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (run : marshal (callArgs buf entries views groups count) program ix entries views
      { s with stackSp := buf } = .ok () u) :
    CpiInvokeSpec s u (callArgs buf entries views groups count) program ix entries views ∧
      u.stackSp = buf ∧ u.slot = s.slot := by
  obtain ⟨⟨⟩, v, infos, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, w, metas, instr⟩ := (bind_ok_iff ..).mp run
  let ap := buf + UInt64.ofNat (40 + 16 * entries.length)
  let mp := buf + 40
  have limit := s.stackSp.toNat_lt
  have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have A : ap.toNat = buf.toNat + (40 + 16 * entries.length) := u64_add_ofNat_toNat_noWrap (by omega)
  have M : mp.toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have en : (UInt64.ofNat entries.length).toNat = entries.length := Nat.mod_eq_of_lt (by omega)
  have vn : (UInt64.ofNat views.length).toNat = views.length := Nat.mod_eq_of_lt (by omega)
  obtain ⟨vs, vh, vc, _, vt, vi, vf⟩ :=
    writeInfosList_ok_spec views ap { s with stackSp := buf } v (by omega) headers infos
  obtain ⟨ws, wh, wc, _, wt, wm, wf⟩ := writeMetasList_ok_spec entries mp v w (by omega) metas
  obtain ⟨us, uh, uc, _, pk, mptr, num, dp, dl, uf⟩ :=
    writeInstruction_ok_spec buf program.keyPtr mp _ ix.ptr ix.len w u (by omega) instr
  have slot : u.slot = w.slot := by cases instr; rfl
  have tr : u.cpiTrace = w.cpiTrace := by cases instr; rfl
  have vu := infos_trace ap views _ _ _ infos
  have preserve (p : Ptr) (h : s.stackSp.toNat ≤ p.toNat) : u.mem p = s.mem p :=
    (uf p fun hx => by unfold inSpanNat at hx; omega).trans
      ((wf p fun hx => by unfold inSpanNat at hx; omega).trans (vf p fun hx => by unfold inSpanNat at hx; omega))
  refine ⟨⟨pk, dp, dl, ?_, ?_, (by change ap.toNat + 56 * views.length ≤ _; omega), preserve,
    uh.trans (wh.trans vh), uc.trans (wc.trans vc), tr.trans ((metas_trace mp entries _ _ _ metas).trans vu)⟩,
    us.trans (ws.trans vs), slot.trans (wt.trans vt)⟩
  · change decodeCpiMetas u.mem (u.readU64 (buf + 8)) (u.readU64 (buf + 16)).toNat = _
    rw [mptr, num, en]
    exact (decodeCpiMetas_congr mp _ (by omega) fun x hx =>
      uf x fun hx' => by unfold inSpanNat at hx hx'; omega).trans wm
  · change decodeCpiInfos u.mem ap (UInt64.ofNat views.length).toNat = _
    rw [vn]
    apply Eq.trans _ (vi.trans (infos_stack s buf ap views))
    apply decodeCpiInfos_congr ap _ (by omega)
    intro x hx
    exact (uf x fun hx' => by unfold inSpanNat at hx hx'; omega).trans
      (wf x fun hx' => by unfold inSpanNat at hx hx'; omega)

/-- One application peels allocation, both arrays, the instruction header, the syscall, and its rc guard. -/
theorem invokeSigned_spec {reserve : UInt64} {s t : SvmState} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (headers : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (run : invokeSigned reserve program ix entries views groups count s = .ok () t) :
    let buf := s.stackSp - reserve
    let call := callArgs buf entries views groups count
    ∃ u, marshal call program ix entries views { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  intro buf call
  obtain ⟨p, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, size, _, _⟩ := HandlerAuto.stackAlloc_buf aligned room.1 alloc
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [aligned] at hp
  subst p
  obtain ⟨⟨⟩, u, prep, invoke⟩ := (bind_ok_iff ..).mp run
  have sys : CpiStep call 0 u t := cpi_require_rc0_elim (err := id) invoke
  have ⟨wire, sp, slot⟩ := marshal_spec (s := s) (by omega) room.2 headers prep
  have result := signedCall_of_run sys
  refine ⟨u, prep, wire, result, ⟨?_, ?_, result.frame.slotEq.trans slot⟩⟩
  · intro x outside
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
    exact (result.frame.mem x fun h => h.elim (fun h => by rw [sp] at h; omega)
      (fun hw => outside (Or.inr hw))).trans (wire.above x above)
  · have hs := result.frame.stack
    unfold StackStep at hs ⊢
    rw [sp] at hs
    omega

/-- A subrange of the caller's instruction slice, with its byte offset checked before pointer arithmetic. -/
structure IxField (ix : ByteSlice) (off : UInt64) (width : Nat) : Prop where
  fits : off.toNat + width ≤ ix.len.toNat
  noWrap : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64

namespace CpiInvokeSpec

variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView} (h : CpiInvokeSpec s u call program ix entries views)
  (live : s.stackSp.toNat ≤ ix.ptr.toNat) {off : UInt64}

include h live

private theorem fieldRange {n : Nat} (f : IxField ix off n) (pos : 0 < n) :
    (ix.ptr + off).toNat + n ≤ 2 ^ 64 ∧ ∀ x, inSpanNat (ix.ptr + off) n x → u.mem x = s.mem x := by
  obtain ⟨fits, nw⟩ := f
  have addr := u64_add_toNat_noWrap (a := ix.ptr) (b := off) (by omega)
  exact ⟨by omega, fun x hx => h.above x (by unfold inSpanNat at hx; omega)⟩

theorem readU8 (f : IxField ix off 1) :
    u.readU8 ((call.inv u).dataPtr + off) = s.readU8 (ix.ptr + off) := by
  rw [h.dataPtr]
  exact readU8_eq_of_memEqRange (h.fieldRange live f (by decide)).2

theorem readU32 (f : IxField ix off 4) :
    memReadU32 u.mem ((call.inv u).dataPtr + off) = s.readU32 (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readU32_eq_of_memEqRange nw agree

theorem readU64 (f : IxField ix off 8) :
    memReadU64 u.mem ((call.inv u).dataPtr + off) = s.readU64 (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readU64_eq_of_memEqRange nw agree

theorem readPubkey (f : IxField ix off 32) :
    memReadPubkey u.mem ((call.inv u).dataPtr + off) = Verify.readPubkey s (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readPubkey_eq_of_memEqRange nw agree

omit h live in
private theorem bytesEq (s : SvmState) (p : Ptr) : ∀ n, memReadBytes s.mem p n = s.readBytes p n
  | 0 => rfl
  | n + 1 => congrArg (s.mem p :: ·) (bytesEq s (p + 1) n)

theorem readBytes {n : Nat} (f : IxField ix off n) :
    memReadBytes u.mem ((call.inv u).dataPtr + off) n = s.readBytes (ix.ptr + off) n := by
  rw [h.dataPtr, bytesEq]
  cases n with
  | zero => rfl
  | succ n =>
    have ⟨nw, agree⟩ := h.fieldRange live f (Nat.zero_lt_succ _)
    exact SvmState.readBytes_eq_of_mem_eq _ _ _ _ nw fun x l r => agree x ⟨l, r⟩

end CpiInvokeSpec

/-- Lookup in the original view list, in caller order, using the keys at invocation time. -/
theorem CpiInvokeSpec.metaInfo {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (i : Nat) :
    cpiMetaInfo u.mem (call.inv u) i = (expectedCpiMetasList entries)[i]?.bind fun m =>
      resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s call.infosPtr views) (memReadPubkey u.mem m.pubkeyPtr) := by
  simp only [cpiMetaInfo, wire.metas, resolveCpiInfo, wire.infos]

/-- Caller-owned seed descriptors and their backing bytes survive a fresh stack allocation. -/
inductive SeedTable (s : SvmState) : Ptr → List ByteSlice → Prop where
  | nil (p) : SeedTable s p []
  | cons {p part rest} (tableLive : s.stackSp.toNat ≤ p.toNat) (tableEnd : p.toNat + 16 ≤ 2 ^ 64)
      (ptr : s.readU64 p = part.ptr) (len : s.readU64 (p + 8) = part.len)
      (live : s.stackSp.toNat ≤ part.ptr.toNat) (endPtr : part.ptr.toNat + part.len.toNat ≤ 2 ^ 64)
      (tail : SeedTable s (p + 16) rest) : SeedTable s p (part :: rest)

/-- Concatenate slices in runtime order, including any final one-byte bump. -/
def seedBytes (s : SvmState) (parts : List ByteSlice) : List UInt8 :=
  parts.flatMap fun part => s.readBytes part.ptr part.len.toNat

private theorem readAbove64 {s u : SvmState} {p : Ptr}
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (lo : s.stackSp.toNat ≤ p.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) : u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange nw fun x hx => agree x (Nat.le_trans lo hx.1)

theorem SeedTable.decoded {s u : SvmState} {p : Ptr} {parts : List ByteSlice} {bytes}
    (table : SeedTable s p parts) (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (ok : decodeSignerSeedGroup u.mem p parts.length = some bytes) : bytes = seedBytes s parts := by
  induction table generalizing bytes with
  | nil => exact (Option.some.inj ok).symm
  | @cons p part rest lo nw ptr len live endPtr _ ih =>
    have at8 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (a := p) (k := 8) (by omega)
    have p0 := (readAbove64 agree lo (by omega)).trans ptr
    have p8 := (readAbove64 (p := p + 8) agree (by omega) (by omega)).trans len
    simp only [List.length_cons, decodeSignerSeedGroup, memReadU64_eq_readU64, p0, p8] at ok
    split at ok
    · contradiction
    · cases ht : decodeSignerSeedGroup u.mem (p + 16) rest.length with
      | none => rw [ht] at ok; contradiction
      | some tail =>
        rw [ht] at ok
        obtain rfl := Option.some.inj ok
        change _ = s.readBytes part.ptr part.len.toNat ++ seedBytes s rest
        rw [ih ht, CpiInvokeSpec.bytesEq]
        exact congrArg (· ++ seedBytes s rest) (SvmState.readBytes_eq_of_mem_eq _ _ _ _ endPtr
          fun x low _ => agree x (Nat.le_trans live low))

theorem seedBytes_key_bump (s : SvmState) (key bump : Ptr) :
    seedBytes s [⟨key, 32⟩, ⟨bump, 1⟩] = pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump] :=
  congrArg (· ++ [s.readU8 bump]) ((CpiInvokeSpec.bytesEq s key 32).symm.trans (memReadBytes_32_eq_pubkeyToBytes ..))

/-- A single external signer-group record referencing a caller-owned seed table. -/
structure SignerGroup (s : SvmState) (group : Ptr) (parts : List ByteSlice) : Prop where
  live : s.stackSp.toNat ≤ group.toNat
  noWrap : group.toNat + 16 ≤ 2 ^ 64
  count : (s.readU64 (group + 8)).toNat = parts.length
  table : SeedTable s (s.readU64 group) parts

theorem SeedTable.derives {s u : SvmState} {group key p : Ptr} {parts} (table : SeedTable s p parts)
    (ptr : u.readU64 group = p) (count : (u.readU64 (group + 8)).toNat = parts.length)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true) :
    pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key) ∧
      ConcreteIsOffCurvePda (readPubkey u key) := by
  refine ⟨?_, cpiSignedBySeeds_implies_offCurve signed⟩
  unfold cpiSignedBySeeds at signed
  split at signed
  · contradiction
  · change cpiSignedBySeedsLoop u.mem u.callerProgramId key group (0 + 1) = true at signed
    simp only [cpiSignedBySeedsLoop, Bool.or_false] at signed
    split at signed
    · contradiction
    · split at signed
      · contradiction
      · rename_i bytes decoded
        simp only [Bool.and_eq_true, beq_iff_eq] at signed
        rw [memReadU64_eq_readU64, memReadU64_eq_readU64, ptr, count] at decoded
        rw [← table.decoded agree decoded]
        exact signed.1.trans (memReadBytes_32_eq_pubkeyToBytes ..)

theorem SignerGroup.derives {s u : SvmState} {group key : Ptr} {parts} (g : SignerGroup s group parts)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true) :
    pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key) ∧
      ConcreteIsOffCurvePda (readPubkey u key) := by
  obtain ⟨lo, nw, count, table⟩ := g
  have at8 : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  apply table.derives (readAbove64 agree lo (by omega)) _ agree signed
  rw [readAbove64 (p := group + 8) agree (by omega) (by omega), count]

namespace SystemProgram

/-- Encode the 52-byte System CreateAccount instruction, including the complete owner key. -/
@[inline] def writeCreateData (p : Ptr) (lamports space : UInt64) (owner : Ptr) : SolanaM Unit := do
  pubkeyCopy (p + 20) owner
  storeU32 p 0 0
  storeU64 p 4 lamports
  storeU64 p 12 space

@[inline] private def invokeCreate (system payer target : AccountView) (data group : Ptr) : SolanaM Unit :=
  svm_invoke_signed system ⟨data, 52⟩ metas [(payer, 1, 1), (target, 1, 1)] infos [payer, target] seeds group 1

private theorem invokeCreate_eq (system payer target : AccountView) (data group : Ptr) :
    invokeCreate system payer target data group =
      invokeSigned 184 system ⟨data, 52⟩ [(payer, 1, 1), (target, 1, 1)] [payer, target] group 1 := rfl

/-- A checked System CPI with a transaction or PDA payer and one supplied PDA signer group. -/
@[inline] def createAccount (system payer target : AccountView) (lamports space : UInt64)
    (owner group : Ptr) : SolanaM Unit := do
  CPI.checkSystemProg system
  let p ← stackAlloc 56
  writeCreateData p lamports space owner
  invokeCreate system payer target p group

end SystemProgram

private structure CreateData (s v : SvmState) (p owner : Ptr) (lamports space : UInt64) : Prop where
  opcode : v.readU32 p = 0
  amount : v.readU64 (p + 4) = lamports
  size : v.readU64 (p + 12) = space
  key : readPubkey v (p + 20) = readPubkey s owner
  outside : ∀ x, ¬ inSpanNat p 52 x → v.mem x = s.mem x
  sp : v.stackSp = s.stackSp
  slot : v.slot = s.slot
  caller : v.callerProgramId = s.callerProgramId
  handler : v.cpiHandler = s.cpiHandler
  trace : v.cpiTrace = s.cpiTrace

private theorem createData_of_run {s v : SvmState} {p owner lamports space : UInt64}
    (sep : p.toNat + 52 ≤ owner.toNat) (nw : owner.toNat + 32 ≤ 2 ^ 64)
    (run : SystemProgram.writeCreateData p lamports space owner s = .ok () v) :
    CreateData s v p owner lamports space := by
  have p4 : (p + 4).toNat = p.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  have p12 : (p + 12).toNat = p.toNat + 12 := u64_add_ofNat_toNat_noWrap (k := 12) (by omega)
  have p20 : (p + 20).toNat = p.toNat + 20 := u64_add_ofNat_toNat_noWrap (k := 20) (by omega)
  obtain ⟨⟨⟩, a, copy, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, b, op, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, c, amt, sz⟩ := (bind_ok_iff ..).mp run
  have ha := (pubkeyCopy_ok_iff _ _ _ _ (Or.inl (by change (p + 20).toNat + 32 ≤ owner.toNat; omega))
    (by omega) nw).mp copy
  have hb := (storeU32_ok_iff ..).mp op
  rw [UInt64.add_zero] at hb
  have hc := (storeU64_ok_iff ..).mp amt
  have hv := (storeU64_ok_iff ..).mp sz
  have fa : memEqOutside a.mem s.mem (inSpan (p + 20) 32) :=
    ha ▸ fun x hx => mem_writePubkey_outside_span _ _ _ _ (by omega) hx
  have fb : memEqOutside b.mem a.mem (inSpan p 4) :=
    hb ▸ fun x hx => mem_writeU32_outside _ _ _ _ (by omega) hx
  have fc : memEqOutside c.mem b.mem (inSpan (p + 4) 8) :=
    hc ▸ fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) hx
  have fv : memEqOutside v.mem c.mem (inSpan (p + 12) 8) :=
    hv ▸ fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) hx
  have before {w r : Ptr} {wl rl : UInt64} (h : w.toNat + wl.toNat ≤ r.toNat ∨ r.toNat + rl.toNat ≤ w.toNat) :
      spansDisjoint w wl r rl := h
  have words := fun {w r : Ptr} {a b : SvmState} (fr : memEqOutside a.mem b.mem (inSpan w 8))
      (hd : spansDisjoint w 8 r 4) (bound : r.toNat + 4 ≤ 2 ^ 64) =>
    readU32_eq_of_memEqRange bound (memEqRange_of_memEqOutside_span fr hd)
  have small : (4 : UInt64).toNat = 4 := rfl
  have word : (8 : UInt64).toNat = 8 := rfl
  have key : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, ?_, hv ▸ SvmState.readU64_writeU64_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [words fv (before (Or.inr (by omega))) (by omega),
      words fc (before (Or.inr (by omega))) (by omega), hb, readU32_writeU32_same]
  · exact (readU64_eq_of_memEqRange (by omega)
      (memEqRange_of_memEqOutside_span fv (before (Or.inr (by omega))))).trans
        (hc ▸ SvmState.readU64_writeU64_same _ _ _)
  · have keep {w : Ptr} {n : UInt64} {a b : SvmState} (fr : memEqOutside a.mem b.mem (inSpan w n))
        (left : w.toNat + n.toNat ≤ (p + 20).toNat) : readPubkey a (p + 20) = readPubkey b (p + 20) :=
      readPubkey_eq_of_memEqRange (by omega) (memEqRange_of_memEqOutside_span fr (Or.inl left))
    rw [keep fv (by omega), keep fc (by omega), keep fb (by omega), ha, readPubkey_writePubkey_same _ _ _ (by omega)]
  · intro x hx
    apply (fv x _).trans ((fc x _).trans ((fb x _).trans (fa x _))) <;>
      intro inside <;> apply hx <;> unfold inSpan at inside <;> unfold inSpanNat <;> omega
  all_goals rw [hv, hc, hb, ha]; rfl

abbrev AccountHeader (a : AccountView) := ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64

private theorem keyAbove {s u : SvmState} {a : AccountView} (header : AccountHeader a)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) : accKey u a = accKey s a := by
  have sep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have ⟨lo, nw⟩ := header
  have addr : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => agree x (by have := hx.1; omega)

/-- Identify the callee by its original caller-side program key. -/
theorem CpiInvokeSpec.programKey {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (header : AccountHeader program)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : memReadPubkey u.mem (call.inv u).progKeyPtr = accKey s program := by
  rw [wire.programPtr]
  exact keyAbove header hi wire.above

private theorem resolveViews {s u : SvmState} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) (key : Pubkey) (ip : Ptr)
    (views : List AccountView) (headers : ∀ a ∈ views, AccountHeader a) :
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s ip views) key =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip views) key := by
  induction views generalizing ip with
  | nil => rfl
  | cons a rest ih =>
    have eq := keyAbove (headers a List.mem_cons_self) hi agree
    have tail := ih (ip + 56) fun b hb => headers b (List.mem_cons_of_mem _ hb)
    unfold resolveKey at tail ⊢
    simp only [expectedCpiInfosList, List.find?_cons, tail]
    change accKey u a = accKey s a at eq
    change (match @BEq.beq Pubkey instBEqOfDecidableEq (accKey u a) key with
      | true => _ | false => _) = _
    rw [eq]
    rfl

/-- Resolve an expected meta entirely in caller memory, including duplicate and reordered infos. -/
theorem CpiInvokeSpec.lookup {s u call program ix entries views i a w sg}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ha : AccountHeader a) (headers : ∀ v ∈ views, AccountHeader v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta a w sg)) :
    cpiMetaInfo u.mem (call.inv u) i =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s a) := by
  rw [wire.metaInfo, idx]
  change resolveKey _ _ (accKey u a) = _
  rw [keyAbove ha hi wire.above, resolveViews hi wire.above _ _ _ headers]

private theorem infoAbove {s u : SvmState} {a : AccountView} (p : Ptr) (header : AccountHeader a)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) :
    expectedCpiInfo u p a = expectedCpiInfo s p a := by
  have sep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨lo, nw⟩ := header
  have field (n : Nat) (hn : n < 88) : (a + UInt64.ofNat n).toNat = a.toNat + n :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have len : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := field 80 (by decide)
  have sig : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := field 1 (by decide)
  have wr : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := field 2 (by decide)
  unfold expectedCpiInfo
  rw [readAbove64 (p := a + ABI.accDataLenOffset) agree (by omega) (by omega),
    agree (a + ABI.accIsSignerOffset) (by omega), agree (a + ABI.accIsWritableOffset) (by omega)]

/-- Memory layout and signer-source facts needed to identify the new account as a PDA. -/
structure CreateAccountInputs (s : SvmState) (system payer target : AccountView)
    (owner group : Ptr) (parts : List ByteSlice) : Prop where
  room : StackRoom s 240
  systemHeader : AccountHeader system
  payerHeader : AccountHeader payer
  targetHeader : AccountHeader target
  ownerLive : s.stackSp.toNat ≤ owner.toNat
  ownerEnd : owner.toNat + 32 ≤ 2 ^ 64
  distinctKeys : accKey s payer ≠ accKey s target
  nonSigner : s.mem (target + ABI.accIsSignerOffset) = 0
  seeds : SignerGroup s group parts

/-- CreateAccount has a 56-byte payload allocation followed by 184 bytes of descriptors. -/
def createCall (s : SvmState) (payer target : AccountView) (group : Ptr) : CpiCallArgs :=
  callArgs (s.stackSp - 56 - 184) [(payer, 1, 1), (target, 1, 1)] [payer, target] group 1

/-- Facts about the request at the handler boundary and its actual writeback to the caller. -/
structure CreateAccountPdaSpec (s u t : SvmState) (call : CpiCallArgs) (system payer target : AccountView)
    (lamports space : UInt64) (owner : Ptr) (parts : List ByteSlice) : Prop where
  wire : CpiInvokeSpec s u call system ⟨s.stackSp - 56, 52⟩ [(payer, 1, 1), (target, 1, 1)] [payer, target]
  program : memReadPubkey u.mem (call.inv u).progKeyPtr = systemProgId
  length : (call.inv u).dataLen = 52
  opcode : memReadU32 u.mem (call.inv u).dataPtr = 0
  amount : memReadU64 u.mem ((call.inv u).dataPtr + 4) = lamports
  size : memReadU64 u.mem ((call.inv u).dataPtr + 12) = space
  ownerKey : memReadPubkey u.mem ((call.inv u).dataPtr + 20) = readPubkey s owner
  targetInfo : cpiMetaInfo u.mem (call.inv u) 1 = some (expectedCpiInfo s (call.infosPtr + 56) target)
  targetKey : memReadPubkey u.mem target.keyPtr = accKey s target
  writable : (expectedCpiInfo s (call.infosPtr + 56) target).isWritable = true
  derives : pdaDerive (seedBytes s parts) s.callerProgramId = pubkeyToBytes (accKey s target)
  offCurve : ConcreteIsOffCurvePda (accKey s target)
  invoked : SignedCpiCallSpec call u t
  trace : t.cpiTrace = s.cpiTrace ++ [call.inv u]
  frame : StepFrame (writableByte call u) 240 s t

theorem createAccount_pda_spec {s t : SvmState} {system payer target : AccountView}
    {lamports space owner group : UInt64} {parts : List ByteSlice}
    (env : CreateAccountInputs s system payer target owner group parts)
    (run : SystemProgram.createAccount system payer target lamports space owner group s = .ok () t) :
    let call := createCall s payer target group
    ∃ u, s.cpiHandler u.mem (call.inv u) = (0, proposal call u) ∧
      CreateAccountPdaSpec s u t call system payer target lamports space owner parts := by
  intro call
  obtain ⟨sysKey, run⟩ := PeelFrameAuto.bind_checkSystemProg_ok run
  obtain ⟨p, a, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  change p = s.stackSp - 56 at hp
  subst p
  let p := s.stackSp - 56
  have room := env.room.1
  have pn : p.toNat = s.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by change 56 ≤ s.stackSp.toNat; omega)
  obtain ⟨⟨⟩, v, packed, run⟩ := (bind_ok_iff ..).mp run
  have data := createData_of_run (p := p) (by have := env.ownerLive; omega) env.ownerEnd packed
  have vsp : v.stackSp = p := data.sp
  let req : ByteSlice := ⟨p, 52⟩
  rw [SystemProgram.invokeCreate_eq] at run
  have views : ∀ a ∈ [payer, target], AccountHeader a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact env.payerHeader
    · exact List.mem_singleton.mp ht ▸ env.targetHeader
  obtain ⟨u, _, wire, invoked, frame⟩ := invokeSigned_spec (reserve := 184) (ix := req)
    (by decide) (by change 184 ≤ 184; decide)
    (by change StackRoom v 184; unfold StackRoom; rw [vsp]; have := env.room.2; omega)
    views run
  rw [vsp] at wire invoked frame
  change CpiInvokeSpec v u call system req [(payer, 1, 1), (target, 1, 1)] [payer, target] at wire
  change SignedCpiCallSpec call u t at invoked
  change StepFrame (writableByte call u) 184 v t at frame
  have safe (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) : v.mem x = s.mem x :=
    data.outside x fun h => by unfold inSpanNat at h; omega
  have agree (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    (wire.above x (by rw [vsp]; omega)).trans (safe x hx)
  have keys (a : AccountView) (ha : AccountHeader a) : memReadPubkey u.mem a.keyPtr = accKey s a :=
    keyAbove ha env.room.2 agree
  have pk := keys payer env.payerHeader
  have tk := keys target env.targetHeader
  have base : s.cpiHandler = u.cpiHandler := (wire.handler.trans data.handler).symm
  refine ⟨u, base ▸ invoked.success, ?_⟩
  have lookup := wire.metaInfo 1
  change cpiMetaInfo u.mem (call.inv u) 1 =
    resolveKey (cpiInfoKey u.mem) [expectedCpiInfo v call.infosPtr payer, expectedCpiInfo v (call.infosPtr + 56) target]
      (memReadPubkey u.mem target.keyPtr) at lookup
  have different : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s payer) (accKey s target) = false :=
    @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _ env.distinctKeys
  simp only [resolveKey, List.find?_cons, cpiInfoKey, expectedCpiInfo, pk, tk, different, beq_self_eq_true] at lookup
  let info := expectedCpiInfo s (call.infosPtr + 56) target
  have resolved : cpiMetaInfo u.mem (call.inv u) 1 = some info :=
    lookup.trans (congrArg some (infoAbove _ env.targetHeader env.room.2 safe))
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? =
      some (expectedCpiMeta target 1 1) := by rw [wire.metas]; rfl
  obtain ⟨_, found, rights⟩ := resolveMeta invoked.privileges idx
  obtain rfl := Option.some.inj (resolved.symm.trans found)
  have ns : info.isSigner = false := by change (_ != 0) = false; rw [env.nonSigner]; rfl
  have signed := (rights.signer rfl).resolve_left (by rw [ns]; decide)
  have ⟨derive, curve⟩ := env.seeds.derives agree signed
  have caller : u.callerProgramId = s.callerProgramId := wire.caller.trans data.caller
  have originalWire : CpiInvokeSpec s u call system req [(payer, 1, 1), (target, 1, 1)] [payer, target] := by
    refine { wire with infos := ?_, above := agree, handler := base.symm, caller := caller,
                       trace := wire.trace.trans data.trace }
    rw [wire.infos]
    change expectedCpiInfo v _ payer :: [expectedCpiInfo v _ target] = _
    rw [infoAbove _ env.payerHeader env.room.2 safe, infoAbove _ env.targetHeader env.room.2 safe]
    rfl
  change pdaDerive _ _ = pubkeyToBytes (memReadPubkey u.mem target.keyPtr) at derive
  change ConcreteIsOffCurvePda (memReadPubkey u.mem target.keyPtr) at curve
  rw [caller, tk] at derive
  rw [tk] at curve
  have live : v.stackSp.toNat ≤ req.ptr.toNat := Nat.le_of_eq (congrArg UInt64.toNat vsp)
  have field {off : UInt64} {n : Nat} (fits : off.toNat + n ≤ 52) : IxField req off n :=
    ⟨fits, by change p.toNat + 52 ≤ 2 ^ 64; have := s.stackSp.toNat_lt; omega⟩
  have op := wire.readU32 live (field (off := 0) (by decide))
  rw [UInt64.add_zero, UInt64.add_zero] at op
  refine ⟨originalWire, (originalWire.programKey env.systemHeader env.room.2).trans sysKey, wire.dataLen,
    op.trans data.opcode,
    (wire.readU64 live (field (by decide))).trans data.amount, (wire.readU64 live (field (by decide))).trans data.size,
    (wire.readPubkey live (field (by decide))).trans data.key, resolved, tk, rights.writable rfl, derive, curve,
    invoked, by rw [invoked.trace, wire.trace, data.trace], ?_⟩
  have prefixFrame : StepFrame (writableByte call u) 56 s v :=
    ⟨fun x hout => safe x (Nat.le_of_not_gt fun h => hout (Or.inl h)),
      by unfold StackStep; rw [vsp]; omega, data.slot⟩
  exact prefixFrame.trans_same frame

/-- Eliminate the rc check at the end of a hand-written or typed wrapper. -/
theorem signedCall_of_checked {ip ap n groups count : Ptr} {s t : SvmState} {err : UInt64 → UInt64}
    (run : (do
      let rc ← sysInvokeSignedC ip ap n groups count
      SolanaM.require (rc == 0) (err rc)) s = .ok () t) :
    SignedCpiCallSpec ⟨ip, ap, n, groups, count⟩ s t :=
  signedCall_of_run (cpi_require_rc0_elim run)

/-- Apply a caller's contract after recovering its precondition from the marshalled wire data. -/
theorem CpiInvokeSpec.lift {s u t call program ix entries views Pre Post}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (contract : CpiContract s.cpiHandler Pre Post) (pre : Pre u.mem (call.inv u)) :
    Post u.mem (proposal call u) (call.inv u) :=
  ok.lift (wire.handler.symm ▸ contract) pre

/-- Prove that an entire caller span is preserved by excluding it from each decoded write window. -/
theorem CpiInvokeSpec.preserve {s u t call program ix entries views k p len}
    (wire : CpiInvokeSpec s u call program ix entries views) (frame : StepFrame (writableByte call u) k s t)
    (live : s.stackSp.toNat ≤ p.toNat)
    (outside : ∀ info ∈ expectedCpiInfosList s call.infosPtr views, ∀ x, inSpan p len x →
      cpiAccountWritable u.mem (proposal call u) (call.inv u) info x = false) :
    AccMemUnchanged s t p len := by
  apply frame.accMemUnchanged live
  intro x hx hw
  obtain ⟨info, mem, allowed⟩ := List.any_eq_true.mp hw
  rw [wire.infos] at mem
  rw [outside info mem x hx] at allowed
  contradiction

private theorem infoMember {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rcases List.mem_cons.mp member with rfl | tail
    · have addr : (p + 16).toNat = p.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
      exact ⟨a, List.mem_cons_self, rfl, by change (p + 16).toNat + 8 ≤ _; omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- Lift the exact syscall filter to full serialized slots, including headers and realloc space.
Only caller views that the matching metas allow to write need a dirty slot. -/
theorem CpiInvokeSpec.frameSlots {s u t call program ix entries views}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {tx : ByteArray} {pid : Pubkey} {n : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (b : TxSlotBundle c ms sg tx pid n) {dirty : List Nat} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (cover : ∀ a ∈ views, ∀ p, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p a) = true →
      ∃ j : Fin n, j.val ∈ dirty ∧ b.nonDup j = true ∧ a = b.slotPtr j.val ∧
        s.readU64 (a + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size) :
    MemStackOr s t (b.inDirtySlots dirty) := by
  have syscall := cpi_preserves_other_slots b dirty ok.run fun info mem wr => by
    change info ∈ (call.inv u).infos at mem
    rw [wire.infos] at mem
    obtain ⟨a, ha, fields, scratch⟩ := infoMember call.infosPtr views wire.infosEnd mem
    have allow := fields ▸ wr
    obtain ⟨j, dirtySlot, nd, rfl, len⟩ := cover a ha info.infoPtr allow
    refine ⟨j, dirtySlot, nd, scratch, ?_, ?_, ?_, ?_⟩
    · exact congrArg CpiAccountInfo.ownerPtr fields
    · exact congrArg CpiAccountInfo.lamportsPtr fields
    · exact congrArg CpiAccountInfo.dataPtr fields
    · exact (congrArg CpiAccountInfo.dataLen fields).trans len
  have prep : MemStackOr s u (fun _ => False) :=
    fun x hout => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => hout (Or.inl h)))
  exact AgaveAuto.CpiFrame.prepend prep syscall.2.2.2.2.1

/-- Consume the terminal rc guard left by `svm_peel_cpi` in an existing CPI wrapper. -/
theorem signedCall_of_guard {call : CpiCallArgs} {s u t : SvmState} {rc err : UInt64}
    (invoke : CpiCallSpec call s u rc) (guard : SolanaM.require (rc == 0) err u = .ok () t) :
    SignedCpiCallSpec call s t := by
  obtain ⟨rc0, rfl⟩ := (require_ok_iff ..).mp guard
  exact signedCall_of_run (beq_iff_eq.mp rc0 ▸ invoke.run)

/-- Assemble one meta from its writer and the scratch bytes preserved by later writes. -/
theorem metaCons {s v u : SvmState} {p : Ptr} {a : AccountView} {w sg : UInt8} {n rest}
    (run : CPI.writeMeta p a w sg s = .ok () v) (endPtr : p.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged v u p 16)
    (tail : decodeCpiMetas u.mem (p + 16) n = rest) :
    decodeCpiMetas u.mem p (n + 1) = expectedCpiMeta a w sg :: rest := by
  have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have same := decodeCpiMetas_congr (m1 := u.mem) (m2 := v.mem) p 1 (by omega) fun x hx => (kept x hx).symm
  have one := same.trans (AgaveAuto.CpiFrame.writeMeta endPtr run).1
  exact (congrArg (· :: _) (List.cons.inj one).1).trans (congrArg (_ :: ·) tail)

/-- Assemble one caller info from its writer, the caller header, and later disjoint scratch writes. -/
theorem infoCons {s v w u : SvmState} {p : Ptr} {a : AccountView} {n rest}
    (run : CPI.writeAccountInfo p a v = .ok () w) (endPtr : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged w u p 56) (orig : expectedCpiInfo v p a = expectedCpiInfo s p a)
    (tail : decodeCpiInfos u.mem (p + 56) n = rest) :
    decodeCpiInfos u.mem p (n + 1) = expectedCpiInfo s p a :: rest := by
  have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have same := decodeCpiInfos_congr (m1 := u.mem) (m2 := w.mem) p 1 (by omega) fun x hx => (kept x hx).symm
  have one := same.trans (AgaveAuto.CpiFrame.writeAccountInfo endPtr run).1
  exact (congrArg (· :: _) ((List.cons.inj one).1.trans orig)).trans (congrArg (_ :: ·) tail)

private theorem infoConsAbove {s v w u : SvmState} {p : Ptr} {a : AccountView} {n rest}
    (run : CPI.writeAccountInfo p a v = .ok () w) (endPtr : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged w u p 56) (header : AccountHeader a) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (prep : SymExec.MemBelowSpOr s v (fun _ => False))
    (tail : decodeCpiInfos u.mem (p + 56) n = rest) :
    decodeCpiInfos u.mem p (n + 1) = expectedCpiInfo s p a :: rest :=
  infoCons run endPtr kept (infoAbove _ header hi fun x hx => prep x fun h => h.elim (Nat.not_lt_of_le hx) id) tail

private def SameFields (s t : SvmState) := t = { s with mem := t.mem }
private theorem sameMeta {p a w sg s t} (run : CPI.writeMeta p a w sg s = .ok () t) : SameFields s t := by
  cases run; rfl
private theorem sameInfo {p a s t} (run : CPI.writeAccountInfo p a s = .ok () t) : SameFields s t := by
  cases run; rfl
private theorem sameIx {p pk mp nm dp dl s t}
    (run : CPI.writeInstruction p pk mp nm dp dl s = .ok () t) : SameFields s t := by cases run; rfl
private theorem SameFields.trans {s u t} (h : SameFields u t) (g : SameFields s u) : SameFields s t := by
  unfold SameFields at *; conv => lhs; rw [h, g]

/-- The one to three metas requested by the SDK external-call wrapper. -/
def typedEntries (n : UInt64) (a b c : AccountView) (wa wb wc : UInt8) : List MetaEntry :=
  [(a, wa, 0)] ++ (if n == 2 || n == 3 then [(b, wb, 0)] else []) ++ (if n == 3 then [(c, wc, 0)] else [])

/-- Decode the existing TypedCpiExt wrapper, whose three reserved meta slots put infos at offset 88. -/
theorem typedExternal_spec {s t : SvmState} {program a b c : AccountView} {ix : ByteSlice}
    {n : UInt64} {wa wb wc : UInt8}
    (room : StackRoom s 256) (headers : ∀ e ∈ typedEntries n a b c wa wb wc, AccountHeader e.1)
    (run : callExternalSigned program ix n a wa b wb c wc s = .ok () t) :
    let buf := s.stackSp - 256
    let call : CpiCallArgs := ⟨buf, buf + 88, n, 0, 0⟩
    ∃ u, s.cpiHandler u.mem (call.inv u) = (0, proposal call u) ∧ SignedCpiCallSpec call u t ∧
      CpiInvokeSpec s u call program ix (typedEntries n a b c wa wb wc)
        ((typedEntries n a b c wa wb wc).map Prod.fst) ∧
      StepFrame (writableByte call u) 256 s t := by
  intro buf call
  unfold callExternalSigned at run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  simp only [Bool.or_eq_true, beq_iff_eq] at len
  rcases len with (rfl | rfl) | rfl
  all_goals simp at run
  all_goals
    svm_peel_cpi run
    have fields : SameFields s₁ cpi_pre := by
      dsimp only [cpi_pre]
      have firstPair := (sameInfo hwriteAccountInfo).trans (sameMeta hwriteMeta)
      first
      | exact (sameIx hwriteInstruction).trans firstPair
      | have two := (sameInfo hwriteAccountInfo_1).trans ((sameMeta hwriteMeta_1).trans firstPair)
        first
        | exact (sameIx hwriteInstruction).trans two
        | exact (sameIx hwriteInstruction).trans
            ((sameInfo hwriteAccountInfo_2).trans ((sameMeta hwriteMeta_2).trans two))
    have hp : cpi_pre.stackSp = buf_1 ∧ cpi_pre.cpiHandler = s.cpiHandler := by
      unfold SameFields at fields
      have sp := congrArg SvmState.stackSp fields
      have handler := congrArg SvmState.cpiHandler fields
      rw [sp, handler, hs₁]
      exact ⟨rfl, rfl⟩
    have kept : SymExec.MemBelowSpOr s cpi_pre (fun _ => False) := by
      dsimp only [cpi_pre]
      svm_frame_close
    have prep : StepFrame (fun _ => False) 256 s cpi_pre :=
      ⟨kept, by unfold StackStep; rw [hp.1]; omega, h_cpi_prep.slotEq⟩
    have bounds (off : Nat) (h : off < 256) : (buf_1 + UInt64.ofNat off).toNat = buf_1.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by have := s.stackSp.toNat_lt; omega)
    have stackHi := room.2
    have m40 : (buf_1 + 40).toNat = buf_1.toNat + 40 := bounds 40 (by decide)
    have i88 : (buf_1 + 88).toNat = buf_1.toNat + 88 := bounds 88 (by decide)
    have m16 : (buf_1 + 40 + 16).toNat = buf_1.toNat + 56 := by
      rw [UInt64.add_assoc]; exact bounds 56 (by decide)
    have i56 : (buf_1 + 88 + 56).toNat = buf_1.toNat + 144 := by
      rw [UInt64.add_assoc]; exact bounds 144 (by decide)
    have m32 : (buf_1 + 40 + 32).toNat = buf_1.toNat + 72 := by
      rw [UInt64.add_assoc]; exact bounds 72 (by decide)
    have i112 : (buf_1 + 88 + 112).toNat = buf_1.toNat + 200 := by
      rw [UInt64.add_assoc]; exact bounds 200 (by decide)
    have header := hwriteInstruction_1
    have wire : CpiInvokeSpec s cpi_pre cpi_call program ix (typedEntries cpi_call.infosLen a b c wa wb wc)
        ((typedEntries cpi_call.infosLen a b c wa wb wc).map Prod.fst) := by
      refine ⟨header.program, header.data, header.length, ?_, ?_, ?_,
        fun x hx => kept x fun h => h.elim (Nat.not_lt_of_le hx) id, hp.2, ?_, ?_⟩
      · change decodeCpiMetas cpi_pre.mem (cpi_pre.readU64 (buf_1 + 8))
            (cpi_pre.readU64 (buf_1 + 16)).toNat = _
        rw [header.metas, header.count]
        dsimp only [cpi_pre]
        apply metaCons hwriteMeta (by omega) (by svm_frame_close)
        first
        | rfl
        | apply metaCons hwriteMeta_1 (by omega) (by svm_frame_close)
          first
          | rfl
          | rw [UInt64.add_assoc (buf_1 + 40) 16 16]
            exact metaCons hwriteMeta_2 (by change (buf_1 + 40 + 32).toNat + 16 ≤ _; omega) (by svm_frame_close) rfl
      · change decodeCpiInfos cpi_pre.mem (buf_1 + 88) _ = _
        dsimp only [cpi_pre]
        apply infoConsAbove hwriteAccountInfo (by omega) (by svm_frame_close)
          (headers (a, wa, 0) (by simp [typedEntries])) room.2 (by svm_frame_close)
        first
        | rfl
        | apply infoConsAbove hwriteAccountInfo_1 (by omega) (by svm_frame_close)
            (headers (b, wb, 0) (by simp [typedEntries])) room.2 (by svm_frame_close)
          first
          | rfl
          | rw [UInt64.add_assoc (buf_1 + 88) 56 56]
            exact infoConsAbove hwriteAccountInfo_2 (by change (buf_1 + 88 + 112).toNat + 56 ≤ _; omega)
              (by svm_frame_close) (headers (c, wc, 0) (by simp [typedEntries])) room.2 (by svm_frame_close) rfl
      · first
        | change (buf_1 + 88).toNat + 56 ≤ _
        | change (buf_1 + 88).toNat + 112 ≤ _
        | change (buf_1 + 88).toNat + 168 ≤ _
        omega
      · unfold SameFields at fields; rw [fields, hs₁]; rfl
      · unfold SameFields at fields; rw [fields, hs₁]; rfl
    have ok := signedCall_of_guard h_cpi run
    subst buf_1
    exact ⟨cpi_pre, hp.2 ▸ ok.success, ok, wire, (prep.weaken fun _ => False.elim).trans_same ok.frame⟩

/-- The Allocate form of PDA initialization used by the token extensions API. Its signer-group
record lives in the helper's fresh frame and its seed descriptors live in the caller. -/
theorem allocateWithSeeds_pda_spec {s t : SvmState} {system target : AccountView} {space seeds count : UInt64}
    {parts : List ByteSlice} (room : StackRoom s 144) (header : AccountHeader target)
    (nonSigner : s.mem (target + ABI.accIsSignerOffset) = 0) (table : SeedTable s seeds parts)
    (len : count.toNat = parts.length)
    (run : Token2022.systemAllocateWithSeeds system target space seeds count s = .ok () t) :
    let buf := s.stackSp - 144
    let call : CpiCallArgs := ⟨buf, buf + 56, 1, buf + 128, 1⟩
    pdaDerive (seedBytes s parts) s.callerProgramId = pubkeyToBytes (accKey s target) ∧
      ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧ SignedCpiCallSpec call u t ∧
        (call.inv u).dataLen = 12 ∧ u.readU32 (call.inv u).dataPtr = 8 ∧
        u.readU64 ((call.inv u).dataPtr + 4) = space := by
  intro buf call
  unfold Token2022.systemAllocateWithSeeds at run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkSystemProg_ok run
  svm_peel_cpi run using [Token2022.writeSignerGroup]
  have signed := signedCall_of_guard h_cpi run
  rw [UInt64.add_zero] at hs₂ hs₄
  have fields := (sameIx hwriteInstruction).trans ((sameInfo hwriteAccountInfo).trans (sameMeta hwriteMeta))
  have traceEq := congrArg SvmState.cpiTrace fields
  have caller := congrArg SvmState.callerProgramId fields
  dsimp only at traceEq caller
  rw [hs₅, hs₄, hs₃, hs₂, hs₁] at traceEq caller
  have op : s₈.readU32 (buf_1 + 112) = 8 := by svm_frame_close
  have amount : s₈.readU64 (buf_1 + 112 + 4) = space := by svm_frame_close
  have groupPtr : s₈.readU64 (buf_1 + 128) = seeds := by svm_frame_close
  have groupLen : s₈.readU64 (buf_1 + 128 + 8) = count := by svm_frame_close
  have above : SymExec.MemBelowSpOr s s₈ (fun _ => False) := by svm_frame_close
  have agree (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) := above x fun h => h.elim (Nat.not_lt_of_le hx) id
  have key := keyAbove header room.2 agree
  have hi := room.2
  have m40 : (buf_1 + 40).toNat = buf_1.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by have := s.stackSp.toNat_lt; omega)
  have i56 : (buf_1 + 56).toNat = buf_1.toNat + 56 :=
    u64_add_ofNat_toNat_noWrap (k := 56) (by have := s.stackSp.toNat_lt; omega)
  have metas := metaCons (u := s₈) hwriteMeta (by omega) (by svm_frame_close) (n := 0) rfl
  have infos := infoConsAbove (u := s₈) hwriteAccountInfo (by omega) (by svm_frame_close) header hi
    (by svm_frame_close) (n := 0) rfl
  have instr := hwriteInstruction_1
  have idx : (decodeCpiMetas s₈.mem (cpi_call.inv s₈).metasPtr (cpi_call.inv s₈).metasLen.toNat)[0]? =
      some (expectedCpiMeta target 1 1) := by
    change (decodeCpiMetas _ (s₈.readU64 (buf_1 + 8)) (s₈.readU64 (buf_1 + 16)).toNat)[0]? = _
    rw [instr.metas, instr.count, show (1 : UInt64).toNat = 0 + 1 from rfl, metas]; rfl
  obtain ⟨info, _, rights⟩ := resolveMeta signed.privileges idx
  have member := rights.member
  change info ∈ decodeCpiInfos s₈.mem (buf_1 + 56) 1 at member
  rw [infos] at member
  obtain rfl := List.mem_singleton.mp member
  have ns : (expectedCpiInfo s (buf_1 + 56) target).isSigner = false := by
    change (_ != 0) = false; rw [nonSigner]; rfl
  have auth := (rights.signer rfl).resolve_left (by rw [ns]; decide)
  have derive := (table.derives groupPtr ((congrArg UInt64.toNat groupLen).trans len) agree auth).1
  change pdaDerive _ s₈.callerProgramId = pubkeyToBytes (accKey s₈ target) at derive
  rw [key, caller] at derive
  subst buf_1
  have ok : SignedCpiCallSpec call cpi_pre t := signed
  have dp : (call.inv cpi_pre).dataPtr = buf + 112 := instr.data
  exact ⟨derive, cpi_pre, ok.trace.trans (congrArg (· ++ [call.inv cpi_pre]) traceEq),
    ok, instr.length, dp ▸ op, dp ▸ amount⟩

namespace Benchmark

open Lean Elab Command in
local elab "measure_cpi_proof " decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2500 * 1000 then throwError "CPI proof exceeded 2,500 heartbeats ({used / 1000})"
  logInfo m!"CPI proof used {used / 1000} heartbeats"

measure_cpi_proof
/-- One signed meta, two caller infos, nine payload bytes and a callee postcondition. -/
private theorem signedMarket {s t : SvmState} {program market extra : AccountView} {p group : Ptr}
    {Post : (Ptr → UInt8) → (Ptr → UInt8) → CpiInvocation → Prop}
    (room : StackRoom s 168) (live : s.stackSp.toNat ≤ p.toNat) (endPtr : p.toNat + 9 ≤ 2 ^ 64)
    (headers : ∀ a ∈ [extra, market], AccountHeader a) (op : s.readU8 p = 23)
    (contract : CpiContract s.cpiHandler (fun mem inv => inv.dataLen = 9 ∧ mem inv.dataPtr = 23) Post)
    (run : invokeSigned 168 program ⟨p, 9⟩ [(market, 1, 1)] [extra, market] group 1 s = .ok () t) :
    let call := callArgs (s.stackSp - 168) [(market, 1, 1)] [extra, market] group 1
    ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧ Post u.mem (proposal call u) (call.inv u) ∧
      memReadU64 u.mem ((call.inv u).dataPtr + 1) = s.readU64 (p + 1) ∧
      cpiMetaInfo u.mem (call.inv u) 0 = resolveKey (cpiInfoKey s.mem)
        (expectedCpiInfosList s call.infosPtr [extra, market]) (accKey s market) ∧
      StepFrame (writableByte call u) 168 s t := by
  intro call
  obtain ⟨u, _, wire, invoked, frame⟩ := invokeSigned_spec (by decide) (by change 168 ≤ 168; decide) room headers run
  have opcode := wire.readU8 live (off := 0) ⟨by change 1 ≤ 9; decide, endPtr⟩
  simp only [UInt64.add_zero] at opcode
  refine ⟨u, invoked.trace.trans (by rw [wire.trace]), wire.lift invoked contract ⟨wire.dataLen, opcode.trans op⟩,
    wire.readU64 live ⟨by change 9 ≤ 9; decide, endPtr⟩, ?_, frame⟩
  exact wire.lookup room.2 (headers market (List.mem_cons_of_mem _ List.mem_cons_self)) headers
    (w := 1) (sg := 1) rfl

measure_cpi_proof
/-- Recover a caller key plus a one-byte bump, the request fields and the frame together. -/
private theorem initPda {s t : SvmState} {sys payer target : AccountView} {owner group key bump : Ptr}
    (env : CreateAccountInputs s sys payer target owner group [⟨key, 32⟩, ⟨bump, 1⟩])
    (run : SystemProgram.createAccount sys payer target 5000 128 owner group s = .ok () t) :
    let call := createCall s payer target group
    ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧
      memReadU32 u.mem (call.inv u).dataPtr = 0 ∧
      memReadU64 u.mem ((call.inv u).dataPtr + 4) = 5000 ∧ memReadU64 u.mem ((call.inv u).dataPtr + 12) = 128 ∧
      memReadPubkey u.mem ((call.inv u).dataPtr + 20) = readPubkey s owner ∧
      pdaDerive (pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump]) s.callerProgramId =
        pubkeyToBytes (accKey s target) ∧
      StepFrame (writableByte call u) 240 s t := by
  obtain ⟨u, _, spec⟩ := createAccount_pda_spec env run
  exact ⟨u, spec.trace, spec.opcode, spec.amount, spec.size, spec.ownerKey,
    (seedBytes_key_bump s key bump) ▸ spec.derives, spec.frame⟩

/- A recording handler checks the bytes it receives. The two tests observe committed memory
   and the trace, exercising successful PDA authorization through the real syscall. -/
private def recordingHandler : VerifyCpiHandler := fun mem inv => Id.run do
  let create := memIsZero32 mem inv.progKeyPtr
  let index := if create then 1 else 0
  let some target := cpiMetaInfo mem inv index | return (1, mem)
  if create then
    let some payer := cpiMetaInfo mem inv 0 | return (1, mem)
    let amount := memReadU64 mem (inv.dataPtr + 4)
    let space := memReadU64 mem (inv.dataPtr + 12)
    let owner := memReadPubkey mem (inv.dataPtr + 20)
    if inv.dataLen != 52 || memReadU32 mem inv.dataPtr != 0 || amount != 5000 || space != 128 ||
        owner != (⟨7, 8, 9, 10⟩ : Pubkey) then return (1, mem)
    let m := memWriteU64 mem payer.lamportsPtr (memReadU64 mem payer.lamportsPtr - amount)
    let m := memWriteU64 m target.lamportsPtr amount
    let m := memWriteU64 (memWriteU64 m (target.infoPtr + 16) space) (target.lamportsPtr + 8) space
    return (0, (writePubkey { SvmState.empty with mem := m } target.ownerPtr owner).mem)
  if memReadU64 mem inv.progKeyPtr != 99 || inv.dataLen != 9 || mem inv.dataPtr != 23 then return (1, mem)
  return (0, memWriteU64 mem target.lamportsPtr (memReadU64 mem (inv.dataPtr + 1)))

private def exerciseCalls : Bool := Id.run do
  let system := ACC_MEM_LO + 0x100
  let program : AccountView := ACC_MEM_LO + 0x200
  let payer : AccountView := ACC_MEM_LO + 0x300
  let target : AccountView := ACC_MEM_LO + 0x400
  let data := ACC_MEM_LO + 0x4000
  let owner := data + 16
  let group := data + 48
  let descriptors := group + 16
  let bump := descriptors + 16
  let caller := 0x55 :: List.replicate 31 0
  let s := { SvmState.empty with callerProgramId := caller, cpiHandler := recordingHandler }
  let s := (s.writeU64 program.keyPtr 99).writeU64 payer.keyPtr 42
  let s := ((s.writeU8 (payer + 1) 1).writeU8 (payer + 2) 1).writeU64 (payer + 72) 6000
  let s := (s.writeBytes target.keyPtr (pdaDerive [2] caller)).writeU8 (target + 2) 1
  let s := ((s.writeU8 data 23).writeU64 (data + 1) 37).writeU8 bump 2
  let s := (writePubkey s owner ⟨7, 8, 9, 10⟩).writeU64 descriptors bump
  let s := ((s.writeU64 (descriptors + 8) 1).writeU64 group descriptors).writeU64 (group + 8) 1
  let .ok () external := invokeSigned 168 program ⟨data, 9⟩ [(target, 1, 1)] [payer, target] group 1 s
    | return false
  let .ok () created := SystemProgram.createAccount system payer target 5000 128 owner group s | return false
  return external.readU64 (target + 72) == 37 && external.readU64 (payer + 72) == 6000 &&
    created.readU64 (target + 72) == 5000 && created.readU64 (payer + 72) == 1000 &&
    created.readU64 (target + 80) == 128 && accOwner created target == readPubkey s owner &&
    external.cpiTrace.length == 1 && created.cpiTrace.length == 1

#guard exerciseCalls

end Benchmark

end LeanSVM.Verify.CpiInvokeAuto

open Lean Elab Command LeanSVM.Verify in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.CpiInvokeAuto.")
