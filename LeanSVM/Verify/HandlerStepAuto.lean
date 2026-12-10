import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.TypedMath

/-! Successful straight-line handler execution. A rule eliminates a bind and returns the
continuation in the rightmost conjunct. Writes also supply a footprint and a stack cost.
The two tactics share the same head-indexed dispatcher and proof-term builder. -/

namespace LeanSVM.Verify.HandlerStepAuto

open AccountFrameAuto MathSpecs SymExec

variable {α β : Type} {s t : SvmState} {r : β}

/-- Lift a state-preserving unit guard while keeping its semantic condition. -/
theorem step_guard {m : SolanaM Unit} {condition : SvmState → Prop} {k : Unit → SolanaM β}
    (spec : ∀ s t, m s = .ok () t ↔ condition s ∧ t = s)
    (run : (m >>= k) s = .ok r t) : condition s ∧ k () s = .ok r t := by
  obtain ⟨⟨⟩, u, ok, next⟩ := step_bind run
  obtain ⟨checked, rfl⟩ := (spec s u).mp ok
  exact ⟨checked, next⟩

/-- Lift the success law generated for each typed field getter, retaining the record projection. -/
theorem step_get {m : SolanaM α} {read : SvmState → α} {k : α → SolanaM β}
    (spec : ∀ v s t, m s = .ok v t ↔ v = read s ∧ t = s)
    (run : (m >>= k) s = .ok r t) : k (read s) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨rfl, rfl⟩ := (spec v s u).mp hv
  exact next

theorem step_loadI64 {p off : Ptr} {k : Int64 → SolanaM β}
    (run : (ConstructiveAuto.loadI64 p off >>= k) s = .ok r t) :
    k (s.readI64 (p + off)) s = .ok r t := run

/-- Successful division requires a nonzero divisor. -/
@[inline] def checkedDiv64 (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM UInt64 := do
  SolanaM.require (b != 0) err
  pure (a / b)

theorem step_checkedDiv64 {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedDiv64 a b err >>= k) s = .ok r t) :
    b ≠ 0 ∧ (a / b).toNat = a.toNat / b.toNat ∧ k (a / b) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨nz, hp⟩ := step_require hv
  obtain ⟨rfl, rfl⟩ := step_final hp
  exact ⟨bne_iff_ne.mp nz, UInt64.toNat_div .., next⟩

theorem step_checkedAddErr {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedAdd64Err a b err >>= k) s = .ok r t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat ∧ k (a + b) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨bound, rfl, nat, rfl⟩ := (checkedAdd64Err_ok_iff ..).mp hv
  exact ⟨bound, nat, next⟩

theorem step_add {a b : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedAdd64 a b >>= k) s = .ok r t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat ∧ k (a + b) s = .ok r t :=
  step_checkedAddErr (err := Err.arithmeticOverflow) run

theorem step_sub {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedSub64 a b err >>= k) s = .ok r t) :
    b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat ∧ k (a - b) s = .ok r t :=
  let ⟨bound, next⟩ := step_checkedSub64 run
  ⟨bound, MathAuto.toNat_sub_eq bound, next⟩

theorem step_mul {a b : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedMul64 a b >>= k) s = .ok r t) :
    a.toNat * b.toNat < 2 ^ 64 ∧ (a * b).toNat = a.toNat * b.toNat ∧ k (a * b) s = .ok r t :=
  let ⟨bound, next⟩ := step_checkedMul64 run
  ⟨bound, MathAuto.toNat_mul_eq bound, next⟩

/-- Eliminate a failed arm even when do notation has pushed a continuation inside it. -/
theorem step_if_fail {c : Prop} [Decidable c] {bad good : SolanaM β}
    (fails : ∀ st, ∃ e, bad st = .err e st) (run : (if c then bad else good) s = .ok r t) :
    ¬c ∧ good s = .ok r t := by
  by_cases hc : c
  · have ⟨e, he⟩ := fails s
    rw [ite_eq_left hc, he] at run
    contradiction
  · exact ⟨hc, by simpa only [ite_eq_right hc] using run⟩

theorem step_if_success {c : Prop} [Decidable c] {bad good : SolanaM β}
    (fails : ∀ st, ∃ e, bad st = .err e st) (run : (if c then good else bad) s = .ok r t) :
    c ∧ good s = .ok r t := by
  by_cases hc : c
  · exact ⟨hc, by simpa only [ite_eq_left hc] using run⟩
  · have ⟨e, he⟩ := fails s
    rw [ite_eq_right hc, he] at run
    contradiction

theorem fail_run (e : UInt64) (s : SvmState) : ∃ err, SolanaM.fail (α := α) e s = .err err s :=
  ⟨e, rfl⟩

theorem bind_fail_run {m : SolanaM α} (k : α → SolanaM β)
    (fails : ∀ st, ∃ e, m st = .err e st) (s : SvmState) : ∃ e, (m >>= k) s = .err e s := by
  obtain ⟨e, he⟩ := fails s
  exact ⟨e, by simp only [Bind.bind, SolanaM.bind, he]⟩

theorem step_if_bind {c : Prop} [Decidable c] {yes no : SolanaM α} {k : α → SolanaM β}
    (run : ((if c then yes else no) >>= k) s = .ok r t) :
    (if c then yes >>= k else no >>= k) s = .ok r t := by
  split <;> rename_i h <;> simpa only [h, ↓reduceIte] using run

/-- The full remaining budget after any framed step, including a data-dependent allocation. -/
theorem remainingRoom {W : Ptr → Prop} {n cost : Nat} (room : StackRoom s n) (fr : StepFrame W cost s t) :
    StackRoom t (n - cost) :=
  ⟨Nat.le_trans (Nat.sub_le_sub_right room.1 cost) fr.stack.1, fr.stackHi room⟩

private theorem byteStep {dst len : Ptr} {m : SolanaM Unit} {bounds : Prop} {bytes : SvmState → Nat → UInt8}
    {k : Unit → SolanaM β}
    (spec : ∀ {u}, m s = .ok () u → StructUpdateAuto.ByteEffect dst len s u bounds (bytes s))
    (run : (m >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u bounds (bytes s) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t := by
  obtain ⟨⟨⟩, u, h, next⟩ := step_bind run
  have eff := spec h
  exact ⟨u, eff, StepFrame.of_symexec eff.frame (PeelFrameAuto.StackStep.of_sp_eq 0 eff.stack), next⟩

theorem step_memset {dst val len : Ptr} {k : Unit → SolanaM β}
    (run : (sysMemset dst val len >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u (dst.toNat + len.toNat ≤ 2 ^ 64) (fun _ => val.toUInt8) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t :=
  byteStep (bytes := fun _ _ => val.toUInt8) StructUpdateAuto.sysMemset_step run

theorem step_memcpy {dst src len : Ptr} {k : Unit → SolanaM β}
    (run : (sysMemcpy dst src len >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u (dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
        (fun i => s.mem (src + UInt64.ofNat i)) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t :=
  byteStep (bytes := fun st i => st.mem (src + UInt64.ofNat i)) StructUpdateAuto.sysMemcpy_step run

private theorem transStackLeft {W : Ptr → Prop} {i j : Nat} {u : SvmState}
    (l : StepFrame (fun _ => False) i s t) (r : StepFrame W j t u) : StepFrame W (i + j) s u :=
  (l.trans r).weaken fun _ h => h.elim False.elim id

private theorem transStackRight {W : Ptr → Prop} {i j : Nat} {u : SvmState}
    (l : StepFrame W i s t) (r : StepFrame (fun _ => False) j t u) : StepFrame W (i + j) s u :=
  (l.trans r).weaken fun _ h => h.elim id False.elim

private theorem setRun {m : SolanaM Unit} {w : SvmState}
    (writes : m s = .ok () w) (eq : t = w) : m s = .ok () t := eq ▸ writes

private theorem frameAtPost {W : Ptr → Prop} {cost : Nat} {post : SvmState}
    (fr : StepFrame W cost s t) (eq : post = t) : StepFrame W cost s post := eq ▸ fr

private theorem roomAtPost {n : Nat} {post : SvmState}
    (room : StackRoom s n) (eq : post = s) : StackRoom post n := eq ▸ room

private theorem require_decide {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem require_beq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) :
    a = b := beq_iff_eq.mp h

private theorem require_bne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = true) :
    a ≠ b := bne_iff_ne.mp h

open Lean Meta Elab Tactic

/-- Check the continuation at registration, so an identity rule cannot make the driver cycle. -/
private partial def checkTail (k rhs : Expr) (out : Expr) : MetaM Unit := do
  let out := out.consumeMData.headBeta
  if out.isAppOfArity ``Exists 2 then
    withLocalDeclD `v (out.getArg! 0) fun v => checkTail k rhs (out.appArg!.beta #[v])
  else if out.isAppOfArity ``And 2 then checkTail k rhs out.appArg!
  else
    let some (_, lhs, tailRhs) := out.eq? | throwError "step spec must end in a continuation run"
    unless lhs.isApp && lhs.appFn!.isApp && lhs.appFn!.appFn! == k && rhs == tailRhs do
      throwError "step spec must end in the original continuation and successful result"

/-- Index only bind eliminators. Local and scoped attributes obey Lean's normal section rules. -/
private initialize specs : SimpleScopedEnvExtension (Name × Name) (Std.HashMap Name Name) ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := ({} : Std.HashMap Name Name)
    addEntry := fun m (head, thm) => m.insert head thm
  }
  registerBuiltinAttribute {
    name := `svm_step_spec
    descr := "successful bind eliminator for svm_peel_body and svm_step_one"
    add := fun decl _ kind => MetaM.run' do
      let (head, rule) ← RuleRegistry.ofTheorem decl
      unless rule.bindForm do throwError "svm_step_spec expects a successful bind as its last premise"
      forallTelescope (← getConstInfo decl).type fun xs out => do
        let some (_, lhs, rhs) := (← inferType xs.back!).eq? | throwError "expected a final run premise"
        unless lhs.isApp && lhs.appFn!.isAppOfArity ``Bind.bind 6 do throwError "expected a final bind premise"
        let k := lhs.appFn!.appArg!
        unless k.isFVar do throwError "step spec needs a universally quantified continuation"
        checkTail k rhs out
      ext.add (head, decl) kind
  }
  return ext

private structure Rule where
  thm : Name
  fact : Name := `hstep
  args : Array Expr := #[]

private def builtin? (n : Name) : Option Rule := do
  match n with
  | ``ConstructiveAuto.loadI64 => return ⟨``step_loadI64, `hread, #[]⟩
  | ``checkedAdd64 => return ⟨``step_add, `hadd, #[]⟩
  | ``checkedSub64 => return ⟨``step_sub, `hsub, #[]⟩
  | ``checkedMul64 => return ⟨``step_mul, `hmul, #[]⟩
  | ``checkedDiv64 => return ⟨``step_checkedDiv64, `hdiv, #[]⟩
  | ``checkedAdd64Err => return ⟨``step_checkedAddErr, `hadd, #[]⟩
  | ``sysMemset => return ⟨``step_memset, `hbytes, #[]⟩
  | ``sysMemcpy => return ⟨``step_memcpy, `hbytes, #[]⟩
  | ``getClockSlot => return ⟨``AgaveAuto.step_getClockSlot, `hclock, #[]⟩
  | _ =>
    -- Parsing, iteration and invocation have their own engines.
    let .str _ name := n | none
    if n == ``sysInvokeSignedC || n == ``CPI.zeroWords || (`LeanSVM.Input).isPrefixOf n ||
        name.startsWith "unpack" then none
    let r ← Engine.builtinRules[n]?
    return ⟨r.thm, r.fact, #[]⟩

private partial def head (e : Expr) : Expr := Id.run do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return head (b.instantiate1 v)
  return e

private def bind? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``SolanaM.bind 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

private def lookup (rules : Std.HashMap Name Name) (op : Expr) : MetaM (Option Rule) := do
  let some n := op.getAppFn.constName? | return none
  let lookupName (n : Name) : MetaM (Option Rule) := do
    if let some thm := rules[n]? then return some { thm }
    return builtin? n
  if let some r ← lookupName n then return some r
  if ← isMatcher n then return none
  if let .str ns field := n then
    let law := ns.str (field ++ "_ok_iff")
    if (← getEnv).contains law && (← getEnv).contains (ns.str "fieldSpans") then
      let spec := #[mkAppN (mkConst law) op.getAppArgs]
      if field.startsWith "get_" then return some ⟨``step_get, `hread, spec⟩
      if field.startsWith "require_" then return some ⟨``step_guard, `hkey, spec⟩
  -- A thin SDK/struct wrapper may expose a known primitive. Never enter an unknown bind body.
  if let some e ← unfoldDefinition? op then
    if let some name := (head e).getAppFn.constName? then return ← lookupName name
  return none

private partial def fails? (op : Expr) : MetaM (Option Expr) := do
  let op := head op
  if op.isAppOfArity ``SolanaM.fail 2 then
    return some (← mkAppOptM ``fail_run #[some (op.getArg! 0), some op.appArg!])
  if let some (m, k) := bind? op then
    if let some bad ← fails? m then return some (← mkAppM ``bind_fail_run #[k, bad])
  return none

private def guardRule? (op : Expr) : MetaM (Option Rule) := do
  unless op.isAppOfArity ``ite 5 do return none
  if let some bad ← fails? (op.getArg! 3) then return some ⟨``step_if_fail, `hguard, #[bad]⟩
  if let some bad ← fails? (op.getArg! 4) then return some ⟨``step_if_success, `hguard, #[bad]⟩
  return none

/-- A cursor always refers to hypotheses in the main goal. Side goals are queued behind it. -/
private structure Cursor where
  rules : Std.HashMap Name Name
  run : FVarId
  frame : Option Expr
  room : Option Expr
  frameName : Name
  initialRoom : Option Expr
  frameRoom : Option Expr
  advanced : Bool := false

private def addHyp (n : Name) (pf : Expr) (ty? : Option Expr := none) (fresh := true) : TacticM Expr :=
  withMainContext do
    let ty ← match ty? with | some ty => pure ty | none => inferType pf
    let ctx ← getLCtx
    let n := if fresh then ctx.getUnusedName n else n
    let g ← (← getMainGoal).assert n ty pf
    let (id, g) ← g.intro1P
    replaceMainGoal [g]
    return mkFVar id

private def discard (ids : Array FVarId) : TacticM Unit := do
  replaceMainGoal [← (← getMainGoal).tryClearMany ids]

private def normalizedFact (pf ty : Expr) : MetaM Expr := do
  if let some (_, b, rhs) := ty.eq? then
    if rhs.isConstOf ``Bool.true then
      let rule? := if b.isAppOf ``Decidable.decide then some ``require_decide
        else if b.isAppOf ``BEq.beq then some ``require_beq
        else if b.isAppOf ``bne then some ``require_bne else none
      if let some rule := rule? then
        if let some h ← observing? (mkAppM rule #[pf]) then return h
  return pf

private def isRoom (ty : Expr) : Bool :=
  ty.isAppOfArity ``StackRoom 2 || ty.isAppOfArity ``PeelFrameAuto.StackRoom 2

private def roomAt? (s : Expr) : MetaM (Option Expr) := do
  return ← (← getLCtx).findDeclRevM? fun d => do
    unless isRoom d.type do return none
    if ← withReducible (isDefEq (d.type.getArg! 0) s) then return some d.toExpr
    return none

private def roomBound? (room : Option Expr) (ty : Expr) : MetaM (Option Expr) := do
  let some hr := room | return none
  unless ty.isAppOfArity ``LE.le 4 && ty.getArg! 0 == mkConst ``Nat do return none
  let lo ← mkAppM ``And.left #[hr]
  let loTy ← inferType lo
  unless ← isDefEq loTy.appArg! ty.appArg! do return none
  let bound ← mkLe (ty.getArg! 2) (loTy.getArg! 2)
  unless ← isDefEq (← mkDecide bound) (mkConst ``Bool.true) do return none
  return some (← mkAppM ``Nat.le_trans #[← mkDecideProof bound, lo])

/-- Most rules have just one explicit argument. For stack rules (and user specs), match the
run first, then discharge the instantiated premises or return them as ordinary Lean goals. -/
private def applyRule (rule : Rule) (run : Expr) (room : Option Expr) : TacticM Expr := do
  let lemma ← mkConstWithFreshMVarLevels rule.thm
  let (xs, bis, _) ← forallMetaTelescope (← inferType lemma)
  let last := xs.back!
  unless ← isDefEq (← inferType last) (← inferType run) do
    throwError "step rule {rule.thm} does not match {← inferType run}"
  last.mvarId!.assign run
  let mut j := 0
  for i in [:xs.size - 1] do
    let x := xs[i]!
    if ← x.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType x)
    if bis[i]! == .instImplicit then
      x.mvarId!.assign (← synthInstance ty)
    else if bis[i]! == .default then
      if let some arg := rule.args[j]? then
        unless ← isDefEq (← inferType arg) ty do throwError "invalid premise for {rule.thm}"
        x.mvarId!.assign arg
        j := j + 1
      else
        let goal ← mkFreshExprSyntheticOpaqueMVar ty
        if let some proof ← roomBound? room ty then goal.mvarId!.assign proof
        else unless ← Engine.closeSide goal.mvarId! do appendGoals [goal.mvarId!]
        x.mvarId!.assign goal
  for x in xs do
    unless ← x.mvarId!.isAssigned do throwError "could not infer a parameter of step rule {rule.thm}"
  instantiateMVars (mkAppN lemma xs)

private def setFrame (c : Cursor) (leaf : Expr) : TacticM Cursor := withMainContext do
  let emptyWall (ty : Expr) :=
    let w := ty.getArg! 0
    w.isLambda && w.bindingBody!.isConstOf ``False
  let fr ← match c.frame with
    | some prev => do
      let leafTy ← inferType leaf
      let rule := if emptyWall (← inferType prev) then ``transStackLeft
        else if emptyWall leafTy then ``transStackRight else ``StepFrame.trans
      mkAppM rule #[prev, leaf]
    | none => pure leaf
  let ty ← Core.betaReduce (← inferType fr)
  let cost := ty.getArg! 1
  let cost ← if !cost.hasFVar then whnfD cost else pure cost
  let frame ← addHyp c.frameName fr (some (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 cost))) false
  let room ← match c.room with
    | none => pure none
    | some hr => do
      let pf ← mkAppM ``remainingRoom #[hr, leaf]
      let ty ← inferType pf
      let n := (← inferType hr).appArg!
      let spent := (← inferType leaf).getArg! 1
      let budget ← if ← isDefEq spent (mkNatLit 0) then pure n
        else if !ty.appArg!.hasFVar then whnfD ty.appArg! else pure ty.appArg!
      some <$> addHyp `hroom pf (some (mkApp ty.appFn! budget)) false
  return { c with frame := frame, room }

/-- Use the generated record law when the corresponding span is available in the context. -/
private def recordUpdate (op pre eq ty : Expr) : TacticM Unit := do
  let some (.str ns field) := op.getAppFn.constName? | return
  unless field.startsWith "set_" && op.getAppNumArgs == 2 do return
  let law := ns.str (field ++ "_read")
  unless (← getEnv).contains law && (← getEnv).contains (ns.str "size") do return
  let some (α, _, w) := ty.eq? | return
  unless α.isConstOf ``SvmState do return
  let base := op.getArg! 0
  let validity := mkApp2 (mkConst ``SpanValid) base (mkConst (ns.str "size"))
  let some hv ← (← getLCtx).findDeclRevM? (fun d => do
    unless d.type.isAppOf ``SpanValid do return none
    if ← isDefEq d.type validity then return some d.toExpr
    return none) | return
  let actual := mkApp op pre
  let ok ← mkAppM ``SvmStep.ok #[mkConst ``Unit.unit, w]
  unless ← isDefEq actual ok do return
  let writes := mkExpectedPropHint (← mkEqRefl ok) (← mkEq actual ok)
  let run ← mkAppM ``setRun #[writes, eq]
  let pf ← mkAppM law (op.getAppArgs ++ #[hv, run])
  let _ ← addHyp `hupdate pf
  pure ()

/-- Eliminate only outer existentials. Project the right-associated conjunction without running
a tactic on its contents. Its last leaf is always the continuation, even if earlier leaves are runs. -/
private partial def unpack (c : Cursor) (op pre pf ty : Expr) (fact : Name) (temps : Array FVarId := #[]) :
    TacticM Cursor := withMainContext do
  if ty.isAppOfArity ``Exists 2 then
    let α := ty.getArg! 0
    let pred := ty.appArg!
    let suggested := if α.isConstOf ``SvmState then `st else if pred.isLambda then pred.bindingName! else `v
    let name := (← getLCtx).getUnusedName suggested
    let g ← getMainGoal
    let target ← g.getType
    unless ← isProp target do throwError "eliminating a successful intermediate state requires a proposition goal"
    let kTy := Expr.forallE name α (.forallE `facts (mkApp pred (.bvar 0)).headBeta target .default) .default
    let k ← mkFreshExprSyntheticOpaqueMVar kTy
    g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α pred target pf k)
    let (_, g) ← k.mvarId!.intro name
    let (h, g) ← g.intro `facts
    replaceMainGoal [g]
    return ← g.withContext do unpack c op pre (mkFVar h) (← h.getType) fact (temps.push h)
  let mut p := pf
  let mut body := ty
  let mut frame := none
  let mut sym := none
  while body.isAppOfArity ``And 2 do
    let a := body.getArg! 0
    let b := body.appArg!
    let left := mkApp3 (mkConst ``And.left) a b p
    if a.isAppOfArity ``StepFrame 4 then frame := some left
    else if a.isAppOfArity ``SymFrame 3 then sym := some left
    else if a.isAppOfArity ``StackStep 3 && sym.isSome then
      frame := some (← mkAppM ``StepFrame.of_symexec #[sym.get!, left])
    else
      let _ ← addHyp fact (← normalizedFact left a)
      recordUpdate op pre left a
    p := mkApp3 (mkConst ``And.right) a b p
    body := b
  let some (_, lhs, rhs) := body.eq? | throwError "step spec must end in a successful continuation"
  unless rhs.isAppOfArity ``SvmStep.ok 3 && lhs.isApp do throwError "expected a continuation run"
  if let some fr := frame then
    let ty ← inferType fr
    unless (← isDefEq (ty.getArg! 2) pre) && (← isDefEq ty.appArg! lhs.appArg!) do
      throwError "step frame endpoints must match the peeled action"
  else unless ← isDefEq pre lhs.appArg! do
    throwError "a state-changing step spec must include a StepFrame"
  let c' ← if let some leaf := frame then setFrame c leaf else pure c
  let ty := mkApp2 body.appFn!.appFn! (mkApp (head lhs.appFn!) lhs.appArg!) rhs
  let run ← addHyp (← c.run.getUserName) p (some ty) false
  let mut old := temps.push c.run
  if c.frame != c'.frame then
    if let some fr := c.frame then old := old.push fr.fvarId!
    if let some hr := c.room then
      if c.initialRoom != some hr then old := old.push hr.fvarId!
  discard old
  return { c' with run := run.fvarId!, advanced := true }

private def finish (c : Cursor) : TacticM Cursor := withMainContext do
  let facts ← mkAppM ``step_final #[mkFVar c.run]
  let val ← mkAppM ``And.left #[facts]
  let some (_, a, b) := (← inferType val).eq? | unreachable!
  unless a == b do let _ ← addHyp `hret val
  let eq ← addHyp `hpost (← mkAppM ``And.right #[facts])
  let frame ← withMainContext do
    let pf ← if let some fr := c.frame then mkAppM ``frameAtPost #[fr, eq]
      else mkAppM ``StepFrame.of_eq #[eq, .lam `_ (mkConst ``Ptr) (mkConst ``False) .default, mkNatLit 0]
    addHyp c.frameName pf none false
  let room ← withMainContext do
    if let some hr := c.room then return some (← addHyp `hroom (← mkAppM ``roomAtPost #[hr, eq]) none false)
    return none
  let mut old := #[c.run]
  if let some fr := c.frame then old := old.push fr.fvarId!
  if let some hr := c.room then
    if c.initialRoom != some hr then old := old.push hr.fvarId!
  discard old
  return { c with frame := frame, room, advanced := true }

private partial def drive (c : Cursor) (one : Bool) : TacticM Cursor := withMainContext do
  let run := mkFVar c.run
  let some (_, lhs, _) := (← c.run.getType).eq? | throwError "expected a run equation"
  let fn := head lhs.appFn!
  let bound := bind? fn
  let op := head (bound.map (·.1) |>.getD fn)
  if bound.isNone && (op.isAppOf ``Pure.pure || op.isAppOf ``SolanaM.pure) then
    return ← finish c
  let next? ← if op.isAppOf ``ite then do
    if let some rule ← guardRule? op then
      if bound.isSome then
        let dist ← mkAppM ``step_if_bind #[run]
        let some (_, left, _) := (← inferType dist).eq? | unreachable!
        let some rule ← guardRule? left.appFn! | unreachable!
        pure (some (rule, dist))
      else pure (some (rule, run))
    else pure none
  else if (bind? op).isSome then
    pure (some (⟨``step_bind_assoc, `hstep, #[]⟩, run))
  else if let some rule ← lookup c.rules op then
    let h ← if bound.isNone then mkAppM ``step_terminal #[run] else pure run
    pure (some (rule, h))
  else pure none
  let some (rule, h) := next? | return c
  let pf ← applyRule rule h c.room
  let next ← unpack c op lhs.appArg! pf (← inferType pf) rule.fact
  if one && rule.thm != ``step_bind_assoc then return next
  drive next one

private def peel (h : Ident) (room frame : Option Ident) (one : Bool) : TacticM Unit := withMainContext do
  let id ← getFVarId h
  let some (_, lhs, rhs) := (← id.getType).eq? | throwError "expected a successful SolanaM run"
  unless lhs.isApp && rhs.isAppOfArity ``SvmStep.ok 3 do throwError "expected a successful SolanaM run"
  let s := lhs.appArg!
  let name := (frame.map (·.getId)).getD `hframe
  let prev := (← getLCtx).findFromUserName? name
  let fr := prev.bind fun d =>
    if d.type.isAppOfArity ``StepFrame 4 && d.type.appArg! == s then some d.toExpr else none
  if frame.isSome && prev.isSome && fr.isNone then
    throwError "existing accumulator {name} must be a StepFrame ending at the current state"
  let ctx ← getLCtx
  let name := if fr.isNone then ctx.getUnusedName name else name
  let start ← match fr with
    | some f => do pure ((← inferType f).getArg! 2)
    | none => pure s
  let supplied ← room.mapM fun r => mkFVar <$> getFVarId r
  let mut hr ← roomAt? s
  let mut initRoom ← roomAt? start
  if let some h := supplied then
    let ty ← inferType h
    unless isRoom ty do throwError "expected a StackRoom hypothesis"
    if ← isDefEq (ty.getArg! 0) s then hr := some h
    else if ← isDefEq (ty.getArg! 0) start then initRoom := some h
    else throwError "StackRoom must describe the current state or the start of the accumulator"
  if start == s then initRoom := hr
  if hr.isNone then
    if let some f := fr then
      if let some initial := initRoom then hr := some (← mkAppM ``remainingRoom #[initial, f])
  let env ← getEnv
  -- Lean initializes attributes at import time. The defining module can already use the core rules.
  let rules := if isAttribute env `svm_step_spec then specs.getState env else {}
  let c ← drive ⟨rules, id, fr, hr, name, hr, initRoom, false⟩ one
  unless c.advanced do
    if one then throwErrorAt h "no straight-line step at this boundary"
    return
  withMainContext do
    let fr ← match c.frame with
      | some fr => pure fr
      | none =>
        let wall := Expr.lam `_ (mkConst ``Ptr) (mkConst ``False) .default
        addHyp name (← mkAppM ``StepFrame.refl #[wall, mkNatLit 0, s])
    if let some hr := c.frameRoom then
      let mem ← mkAppM ``StepFrame.to_memStackOr #[fr, ← mkAppM ``And.right #[hr]]
      let _ ← addHyp `hmem mem none false
      pure ()

/-- Peel one recognized action, leaving the residual run under the same name. -/
syntax "svm_step_one " ident (" using " ident)? (" with " ident)? : tactic

/-- Peel the straight-line prefix and expose the accumulated frame at the stopping state. -/
syntax "svm_peel_body " ident (" using " ident)? (" with " ident)? : tactic

elab_rules : tactic
  | `(tactic| svm_step_one $h $[using $room]? $[with $fr]?) => peel h room fr true
  | `(tactic| svm_peel_body $h $[using $room]? $[with $fr]?) => peel h room fr false

namespace SelfTest

svm_struct Counter where
  | tag : u8
  | balance : u64

/-- A straight-line benchmark with two writes to a typed account. -/
def update (p src fee scale divisor : UInt64) : SolanaM UInt64 := do
  let tag ← Counter.get_tag p
  SolanaM.require (tag == 1) 1
  let balance ← Counter.get_balance p
  let len ← loadU16 src 0
  SolanaM.require (len != 0) 2
  let delta ← loadU64 src 8
  requirePos64 delta
  let sum ← checkedAdd64 balance delta
  let net ← checkedSub64 sum fee
  let product ← checkedMul64 net scale
  let q ← checkedDiv64 product divisor
  Counter.set_balance p q
  let version ← loadU8 src 2
  SolanaM.require (version == 3) 3
  Counter.set_tag p version
  pure q

local elab "check_body_budget " proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2500 * 1000 then throwError "15-step handler used {used / 1000} heartbeats (limit 2500)"
  logInfo m!"15-step handler with record, room and memory postconditions: {used / 1000} heartbeats"

/-- Fifteen actions and a terminal return. The byte read after the first write may alias the counter. -/
theorem update_spec {p src fee scale d q : UInt64} {s t : SvmState} {n : Nat}
    (valid : SpanValid p Counter.size) (room : StackRoom s n)
    (run : update p src fee scale d s = .ok q t) :
    (Counter.read s p).tag = 1 ∧ d ≠ 0 ∧
    q = (((Counter.read s p).balance + s.readU64 (src + 8) - fee) * scale) / d ∧
    Counter.read t p = ⟨3, q⟩ ∧ StackRoom t n ∧
    MemStackOr s t (fun x => WSpan (p + Counter.balanceOff) 8 x ∨ WSpan (p + Counter.tagOff) 1 x) := by
  check_body_budget
    unfold update at run
    svm_peel_body run using room with writes
    refine ⟨hreq, hdiv, hret, ?_, hroom, hmem⟩
    rw [hpost, hupdate_1, hupdate, hret]
    simp only [hreq_3]

/-- Resume a named accumulator, charge each stack operation once, and keep the syscall readback. -/
private theorem scratch {p q d a b : UInt64} {s t : SvmState} (room : StackRoom s 80)
    (run : (do
      let n ← mulDivCeil64 a b d
      let dst ← stackAlloc 16
      memset dst 0 16
      memcpy p dst 16
      let slot ← getClockSlot
      pure (n, slot)) s = .ok (q, s.slot) t) :
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StackRoom t 16 ∧ t.slot = s.slot := by
  svm_step_one run using room with writes
  svm_peel_body run with writes
  exact ⟨congrArg (fun pair : UInt64 × UInt64 => pair.1.toNat) hret |>.trans hmulDiv_2, hroom, writes.slotEq⟩

/-- Failure guards in either direction are evidence. A two-way branch remains available for case analysis. -/
private theorem branchBoundary {s t : SvmState} {p q : Prop} [Decidable p] [Decidable q]
    {flag : Bool} {left right : SolanaM Unit}
    (run : (do
      unless p do SolanaM.fail 1
      if q then SolanaM.fail 2
      if flag then left else right) s = .ok () t) :
    p ∧ ¬q ∧ (if flag then left else right) s = .ok () t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨hguard, hguard_1, run⟩

private theorem loopBoundary {n : Nat} {init r : UInt64} {body : Nat → UInt64 → SolanaM UInt64}
    {s t : SvmState} {ok : Bool}
    (run : (do SolanaM.require ok 1; forRange n body init) s = .ok r t) :
    ok = true ∧ forRange n body init s = .ok r t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨hreq, run⟩

private theorem cpiBoundary {p rc : UInt64} {s t : SvmState}
    (run : (do
      storeU64 p 0 7
      sysInvokeSignedC p 0 0 0 0) s = .ok rc t) :
    ∃ u, StepFrame (WSpan (p + 0) 8) 0 s u ∧ sysInvokeSignedC p 0 0 0 0 u = .ok rc t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨_, hframe, run⟩

end SelfTest

end LeanSVM.Verify.HandlerStepAuto

open LeanSVM.Verify in
#eval Hygiene.auditNamespace "LeanSVM.Verify.HandlerStepAuto."
