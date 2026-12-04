import Proof.DefEqInclusion.Derivation

set_option autoImplicit false

namespace VLean.Inclusion

theorem restriction (p : Buses) (a b : Expr) (mode : Bool)
    (derivation : p.strengthened a b mode) : p.original a b mode := by
  unfold Buses.strengthened at derivation
  unfold Buses.original
  induction derivation <;> first
    | solve | apply VLean.DefEq.defeq_symm <;> assumption
    | solve | apply VLean.DefEq.defeq_red <;> assumption
    | solve | apply VLean.DefEq.defeq_red_ev <;> assumption
    | solve | apply VLean.DefEq.defeq_app <;> assumption
    | solve | apply VLean.DefEq.defeq_app_ev <;> assumption
    | solve | apply VLean.DefEq.defeq_lam <;> assumption
    | solve | apply VLean.DefEq.defeq_pi <;> assumption
    | solve | apply VLean.DefEq.defeq_sort <;> assumption
    | solve | apply VLean.DefEq.defeq_const <;> assumption
    | solve | apply VLean.DefEq.defeq_eta <;> assumption
    | solve | apply VLean.DefEq.defeq_irrel <;> assumption

theorem inclusion (p : Buses) (names : Names) (env : ConLeche.Env)
    (agreement : Agreement p names env) (a b : Expr) (mode : Bool)
    (derivation : p.strengthened a b mode) (depth : Nat)
    (leftScope : Scoped (fun i => i < depth) a)
    (rightScope : Scoped (fun i => i < depth) b) :
    ConLeche.Rules.DefEq env depth (term names id a) (term names id b) := by
  exact transport agreement derivation ⟨fun i => i < depth, id, depth, fun _ h => h, fun _ _ _ _ h => h⟩
     leftScope rightScope

private def ident : Expr := .lam (.sort .zero) (.bvar 0)

private inductive Opening : Expr → List Expr → Nat → Expr → Prop where
  | var (x : Expr) : Opening (.bvar 0) [x] 0 x
  | app (x : Expr) : Opening (.app ident (.bvar 0)) [x] 0 (.app ident x)

private inductive BodyTyping : Expr → Expr → Prop where
  | var (i : Nat) : BodyTyping (.fvar i (.sort .zero)) (.sort .zero)
  | app (i : Nat) : BodyTyping (.app ident (.fvar i (.sort .zero))) (.sort .zero)

private def exampleBuses : Buses where
  env := ⟨fun _ => false, fun _ => 0⟩
  red := fun a b => a = .app ident b
  infer := fun _ _ => False
  fullInfer := BodyTyping
  lnorm := fun _ _ => False
  levelEqArray := fun _ _ => False
  inst := Opening
  spine := fun _ _ _ => False
  shape := fun _ => True
  normal := fun _ _ => False
  natSafe := fun _ _ => False

private theorem exampleAgreement (names : Names) (env : ConLeche.Env) :
    Agreement exampleBuses names env := by
  constructor
  · intro P r d a b h _ _ _
    change a = .app ident b at h
    subst a
    exact ConLeche.Rules.Red.beta (body := .bvar 0)
  · exact fun _ _ _ _ _ h => h.elim
  · intro P r d a b h sc below _
    cases h with
    | var i => exact .fvar (below i sc.1)
    | app i =>
      apply ConLeche.Rules.Infer.app (body := .sort .zero) (ty := .sort .zero)
      · apply ConLeche.Rules.Infer.lam (bt := .sort .zero) (body := .bvar 0)
          (s := .sort (.succ .zero)) (u := .succ .zero)
        · exact fun _ => .sort
        · exact fun _ => .refl
        · exact .fvar (Nat.lt_succ_self _)
      · exact .refl
      · exact fun _ => .fvar (below i sc.2.1)
      · exact fun _ => .refl
  · intro P a b h s
    change a = .app ident b at h
    subst a
    exact s.2
  · exact fun _ _ _ h => h.elim
  · intro P a b h _
    cases h <;> trivial
  · exact fun _ _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · intro r b x o h
    cases h <;> rfl
  · exact fun _ _ _ _ h => h.elim

theorem binderWitness :
    ∃ (p : Buses) (names : Names) (env : ConLeche.Env),
      Agreement p names env ∧
      (∀ (a b reduct : Expr), ¬p.red (.lam a b) reduct) ∧
      p.strengthened (.lam (.sort .zero) (.bvar 0))
        (.lam (.sort .zero) (.app (.lam (.sort .zero) (.bvar 0)) (.bvar 0))) true := by
  let names : Names := ⟨.num .anonymous, .num .anonymous⟩
  refine ⟨exampleBuses, names, ⟨[], []⟩, exampleAgreement _ _, ?_, ?_⟩
  · intro a b reduct eq
    cases eq
  let x := Expr.fvar 7 (.sort .zero)
  apply DefEq.defeq_lam (leftType := .sort .zero) (rightType := .sort .zero)
    (d := 7) (strict := true) (s' := x) (t' := .app ident x)
  · exact fun h => (h rfl).elim
  · decide
  · decide
  · exact Opening.var x
  · exact Opening.app x
  · intro _
    apply DefEq.defeq_symm (strict := true)
    · apply DefEq.defeq_red (a' := x) (strict := true) (present := false)
      · rfl
      · simp
      · exact fun _ => rfl
      · exact fun _ => True.intro
      · exact ⟨rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact fun _ => BodyTyping.var 7
  · exact fun _ => BodyTyping.app 7
  · exact fun _ h => (h rfl).elim
  · exact ⟨rfl, rfl, Or.inr rfl⟩

end VLean.Inclusion
