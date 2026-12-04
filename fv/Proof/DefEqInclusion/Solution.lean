import Proof.DefEqInclusion.Derivation

set_option autoImplicit false

namespace VLean.Inclusion

open ConLeche.Rules (Red Infer)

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
  exact transport agreement derivation id depth leftScope rightScope

private def ident : Expr := .lam (.sort .zero) (.bvar 0)

private inductive Opening : Expr → List Expr → Nat → Expr → Prop where
  | var (x : Expr) : Opening (.bvar 0) [x] 0 x
  | app (x : Expr) : Opening (.app ident (.bvar 0)) [x] 0 (.app ident x)

private def exampleBuses : Buses where
  env := ⟨fun _ => false, fun _ => 0⟩
  red := fun a b => a = .app ident b
  infer := fun _ _ => False
  fullInfer := fun _ _ => False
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
  · intro r d a b h _
    change a = .app ident b at h
    subst a
    exact ConLeche.Rules.Red.beta (body := .bvar 0)
  · exact fun _ _ _ _ h => h.elim
  · exact fun _ _ _ _ h => h.elim
  · intro P a b h s
    change a = .app ident b at h
    subst a
    exact s.2
  · exact fun _ _ _ h => h.elim
  · exact fun _ _ _ h => h.elim
  · exact fun _ _ _ h => h.elim
  · exact fun _ _ h => h.elim
  · intro r b x o h
    cases h <;> rfl
  · intro P b x o h sb sx
    cases h
    · exact sx
    · exact ⟨sb.1, sx⟩
  · exact fun _ _ _ _ h => h.elim

theorem binderWitness :
    ∃ (p : Buses) (names : Names) (env : ConLeche.Env),
      Agreement p names env ∧
      p.strengthened (.pi (.sort .zero) (.bvar 0))
        (.pi (.sort .zero) (.app (.lam (.sort .zero) (.bvar 0)) (.bvar 0))) true := by
  let names : Names := ⟨.num .anonymous, .num .anonymous⟩
  refine ⟨exampleBuses, names, ⟨[], []⟩, exampleAgreement _ _, ?_⟩
  let x := Expr.fvar 7 (.sort .zero)
  apply DefEq.defeq_pi (d := 7) (strict := true) (s' := x) (t' := .app ident x)
  · exact fun h => (h rfl).elim
  · decide
  · decide
  · exact Opening.var x
  · exact Opening.app x
  · intro _
    apply DefEq.defeq_symm (strict := true)
    · apply DefEq.defeq_red (a' := x) (strict := true)
      · rfl
      · exact fun h => (h rfl).elim
      · exact fun _ => True.intro
      · exact ⟨rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Or.inr rfl⟩

end VLean.Inclusion
