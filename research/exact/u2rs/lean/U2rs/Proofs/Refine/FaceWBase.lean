import U2rs.Proofs.Main

/-! # The witness rows `wi_ok`, `wi_dead` over all `ok` runs: the framework (a copy of `Frame/Base` with another `H`)

`H s s'`: the fields of `s` that the tests of a step must not disturb are the same in `s'`.
A lemma of `Gen.lean` says: if `R` is closed under `H` and holds of the input state, it holds of every
state in every `ok` result. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow


namespace U2rs.FaceW
open U2rs.Main

/-- The fields kept (see tools/leanfast/gwframes.py). -/
def H (s s' : Srch) : Prop :=
  (s'.c, s'.allowed, s'.occ, s'.cinf, s'.cobl, s'.pb, s'.lb, s'.nh, s'.nt, s'.cnt, s'.fa, s'.la, s'.obs, s'.nobs, s'.pend, s'.npend, s'.ws, s'.nwit, s'.tour_giveup, s'.st, s'.red, s'.out, s'.hd, s'.tl, s'.tst, s'.zr4, s'.rayidx, s'.tk, s'.crs, s'.cmn, s'.cmx, s'.cdef, s'.badl, s'.runm, s'.aot_l, s'.occ_clean, s'.dirs, s'.pos, s'.code, s'.split_depth, s'.replay_len, s'.replay, s'.collect_on, s'.collected, s'.gw, s'.scr) =
    (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs, s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4, s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.badl, s.runm, s.aot_l, s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on, s.collected, s.gw, s.scr)

theorem H.refl (s : Srch) : H s s := rfl
theorem H.trans {a b c : Srch} (h1 : H a b) (h2 : H b c) : H a c := Eq.trans h2 h1

/-- `R` is closed under `H`. -/
def Cl (R : Srch → Prop) : Prop := ∀ s s', R s → H s s' → R s'
theorem cl_H (s0 : Srch) : Cl (H s0) := fun _ _ h1 h2 => h1.trans h2

/-- "every search state inside `a` satisfies `R`". -/
class Kp (α : Type) where K : (Srch → Prop) → α → Prop
instance (priority := low) instKpAny {α : Type} : Kp α := ⟨fun _ _ => True⟩
instance instKpSrch : Kp Srch := ⟨fun R s => R s⟩
instance instKpProd {α β : Type} [Kp α] [Kp β] : Kp (α × β) := ⟨fun R p => Kp.K R p.1 ∧ Kp.K R p.2⟩
instance instKpCf {α β : Type} [Kp α] [Kp β] : Kp (ControlFlow α β) :=
  ⟨fun R c => match c with | .cont a => Kp.K R a | .done b => Kp.K R b⟩

/-- Every `ok` result of `e` satisfies `Q`. -/
def G {α : Type} (Q : α → Prop) (e : Result α) : Prop := ∀ r, e = ok r → Q r

theorem G.ok {α : Type} {Q : α → Prop} {v : α} (h : Q v) : G Q (Aeneas.Std.Result.ok v) := by
  intro r hr; cases Aeneas.Std.Result.ok_injective hr; exact h

theorem G.bind {α β : Type} {Q : α → Prop} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h1 : G Q x) (h2 : ∀ a, Q a → G P (f a)) : G P (x >>= f) := by
  intro r hr
  obtain ⟨a, ha, hb⟩ := bind_eq_ok hr
  exact h2 a (h1 a ha) r hb

theorem G.ite {α : Type} {Q : α → Prop} {c : Prop} [Decidable c] {a b : Result α}
    (h1 : G Q a) (h2 : G Q b) : G Q (if c then a else b) := by
  split <;> assumption

theorem G.pure {α β : Type} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h : ∀ a, x = Aeneas.Std.Result.ok a → G P (f a)) : G P (x >>= f) := by
  intro r hr
  obtain ⟨a, ha, hb⟩ := bind_eq_ok hr
  exact h a ha r hb

theorem G.true {α : Type} (e : Result α) : G (fun _ => True) e := fun _ _ => trivial

theorem G.loop {α β : Type} {body : α → Result (ControlFlow α β)} {I : α → Prop} {P : β → Prop} {x : α}
    (hb : ∀ x, I x → G (fun cf => match cf with | .cont a => I a | .done b => P b) (body x))
    (hx : I x) : G P (Aeneas.Std.loop body x) := by
  intro r hr
  exact loop_ok_inv body I P (fun x cf hI h => hb x hI cf h) x r hx hr

open Lean Meta Elab Tactic in
/-- Close the goal `R t` (or `K R t`) from a hypothesis component `e : R x`, directly or through
`Cl R` when `H x t` holds by computation. -/
elab "byH" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let cls := (← getLCtx).foldl (init := (#[] : Array Expr)) fun acc d =>
      if d.type.isAppOf ``U2rs.FaceW.Cl then acc.push d.toExpr else acc
    let rec go (fuel : Nat) (e ty : Expr) : MetaM Bool := do
      match fuel with
      | 0 => return false
      | fuel+1 =>
        let s ← saveState
        if ← withReducibleAndInstances (isDefEq ty tgt) then g.assign e; return true
        s.restore
        if ty.getAppFn.isFVar then
          for c in cls do
            let s ← saveState
            try
              let w ← whnfR tgt
              let t := w.appArg!
              let x := ty.appArg!
              let hty ← mkAppM ``U2rs.FaceW.H #[x, t]
              let some hty' ← unfoldDefinition? hty | throwError "H"
              let some (_, a, b) := hty'.eq? | throwError "eq"
              unless ← isDefEq a b do throwError "not H"
              let prf ← mkExpectedTypeHint (← mkEqRefl b) hty
              let pf ← mkAppM' c #[x, t, e, prf]
              if ← isDefEq (← inferType pf) tgt then
                g.assign pf; return true
              s.restore
            catch _ => s.restore
          return false
        let w ← whnfR ty
        let w ← if w.isAppOf ``U2rs.FaceW.Kp.K then withReducibleAndInstances (whnf w) else pure w
        if w.isAppOfArity ``And 2 then
          let a := w.appFn!.appArg!
          let b := w.appArg!
          if ← go fuel (mkApp3 (mkConst ``And.left) a b e) a then return true
          go fuel (mkApp3 (mkConst ``And.right) a b e) b
        else if w.getAppFn.isFVar then go fuel e w
        else return false
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless (← isProp d.type) do continue
      if ← withAssignableSyntheticOpaque (go 12 d.toExpr (← instantiateMVars d.type)) then return
    throwError "byH: no hypothesis fits {tgt}"

/-- Solve a `K R v` goal. -/
macro "kk" : tactic => `(tactic| (repeat' (first
  | exact trivial | byH | (refine Exists.intro ?_ ?_) | (refine And.intro ?_ ?_) | exact rfl)))

open Lean Meta Elab Tactic in
/-- Unfold the `uncurry` that a destructuring `let (a, b) <- ..` leaves in the goal. -/
elab "dpair" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let e := t.appArg!.consumeMData
    let .const n _ := e.getAppFn | throwError "dpair: no"
    unless n.getString! == "uncurry" do throwError "dpair: no"
    let some e' ← unfoldDefinition? e | throwError "dpair: stuck"
    replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! (← whnfCore e'))]

theorem G.mono {α : Type} {Q P : α → Prop} {e : Result α} (h : G Q e) (hi : ∀ a, Q a → P a) : G P e :=
  fun r hr => hi r (h r hr)

open Lean Meta Elab Tactic in
/-- Take apart an existential hypothesis (the post of a loop that returns the fields of the state) and
substitute its equation. -/
elab "dex" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).headBeta
    if t.isAppOf ``Exists then
      let mut g ← getMainGoal
      let mut h := d.fvarId
      repeat
        let ty ← g.withContext do pure (← instantiateMVars (← h.getType)).headBeta
        unless ty.isAppOf ``Exists || ty.isAppOf ``And do break
        let #[c] ← g.cases h | throwError "dex"
        let f := c.fields
        if ty.isAppOf ``And then
          g := c.mvarId; h := f[1]!.fvarId!
        else
          g := c.mvarId; h := f[1]!.fvarId!
      replaceMainGoal [g]
      evalTactic (← `(tactic| subst_vars))
      return
  throwError "dex: no existential"

/-- Walk through a generated function body; `call` handles the calls that have a frame lemma. -/
syntax "frm " ident " (" tactic ")" : tactic
macro_rules
  | `(tactic| frm $R ($call)) => `(tactic| repeat' (first
      | ((with_reducible_and_instances refine G.ok ?_); kk; done)
      | (with_reducible_and_instances refine G.ite ?_ ?_)
      | dex
      | $call:tactic
      | (with_reducible_and_instances refine G.bind (Q := Kp.K $R) ?_ (fun _ _ => ?_))
      | dpair
      | (dsimp only)
      | split
      | (intro _ _; kk; done)))

/-- the bind rule that keeps the whole value of the first part -/
theorem G.bindw {α β : Type} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h : G (fun a => G P (f a)) x) : G P (x >>= f) := by
  intro r hr
  obtain ⟨a, ha, hb⟩ := bind_eq_ok hr
  exact h a ha r hb

/-- `frm` that carries the continuation into the branches of an `if` -/
syntax "frmw " ident " (" tactic ")" : tactic
macro_rules
  | `(tactic| frmw $R ($call)) => `(tactic| repeat' (first
      | ((with_reducible_and_instances refine G.ok ?_); kk; done)
      | (with_reducible_and_instances refine G.ok ?_)
      | (with_reducible_and_instances refine G.ite ?_ ?_)
      | dex
      | $call:tactic
      | (with_reducible_and_instances refine G.bindw (G.ite ?_ ?_))
      | (with_reducible_and_instances refine G.bind (Q := Kp.K $R) ?_ (fun _ _ => ?_))
      | dpair
      | (dsimp only)
      | split
      | (intro _ _; kk; done)))

theorem adm2 {A1 A2 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → Result B => ∀ a1 a2, R a1 → G Q (f a1 a2)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → Result B =>
      ∀ a1 a2 r, f a1 a2 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 ha r hr
  exact h c hc (fun f hf a1 a2 r hr ha => hP f hf a1 a2 ha r hr) a1 a2 r hr ha

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem adm7 {A1 A2 A3 A4 A5 A6 A7 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result B => ∀ a1 a2 a3 a4 a5 a6 a7, R a1 → G Q (f a1 a2 a3 a4 a5 a6 a7)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result B =>
      ∀ a1 a2 a3 a4 a5 a6 a7 r, f a1 a2 a3 a4 a5 a6 a7 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 ha r hr
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 r hr ha => hP f hf a1 a2 a3 a4 a5 a6 a7 ha r hr) a1 a2 a3 a4 a5 a6 a7 r hr ha

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem adm8 {A1 A2 A3 A4 A5 A6 A7 A8 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result B => ∀ a1 a2 a3 a4 a5 a6 a7 a8, R a1 → G Q (f a1 a2 a3 a4 a5 a6 a7 a8)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result B =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 r, f a1 a2 a3 a4 a5 a6 a7 a8 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 ha r hr
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 r hr ha => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 ha r hr) a1 a2 a3 a4 a5 a6 a7 a8 r hr ha

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem adm9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result B => ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9, R a1 → G Q (f a1 a2 a3 a4 a5 a6 a7 a8 a9)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result B =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 r, f a1 a2 a3 a4 a5 a6 a7 a8 a9 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 a9 ha r hr
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 r hr ha => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 ha r hr) a1 a2 a3 a4 a5 a6 a7 a8 a9 r hr ha

end U2rs.FaceW
