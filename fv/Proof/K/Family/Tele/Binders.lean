import Proof.K.Family.Tele.Scope
import Proof.K.Family.Tele.Annotation

/-! The production rule `open-tele-snoc` appends one binder to a telescope
that is already open, while `Opens` conses the first binder. `Binders` is
the circuit's order. Its conversion to `Opens` counts down the shared
parameters and requires that all of them have been opened. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Core Core.Families

/-- A telescope of `t`, extended at its end. The first `shared` binders are
the block's parameters. -/
inductive Binders (annotations : Nat → Option Nat) (Γ : Context) (raw : Bool) (shared : Nat)
    (t : Expr) : List Expr → List Expr → Expr → Prop
  | nil (closed : t.lbr = 0) : Binders annotations Γ raw shared t [] [] t
  | snoc {xs ds : List Expr} {y A X B body : Expr} {d : Nat}
      (rest : Binders annotations Γ raw shared t xs ds y)
      (head : y = .pi A B ∨ (raw = false ∧ Red Γ.1 Γ.2 y (.pi A B)))
      (stripped : shared ≤ xs.length → Strips annotations A X)
      (annotation : Converts Γ A X) (typed : A = X ∨ ∃ u, HasSort Γ X u)
      (fresh : y.fvb ≤ d ∧ (Expr.pi A B).fvb ≤ d)
      (variableScope : TermScoped (fun _ => True) (.fvar d X))
      (closed : y.lbr = 0) (inst : Inst B [.fvar d X] 0 body) :
      Binders annotations Γ raw shared t (xs ++ [.fvar d X]) (ds ++ [A]) body

variable {annotations : Nat → Option Nat} {Γ : Context} {raw : Bool} {shared : Nat}
  {t y z : Expr} {xs ds xs' ds' : List Expr}

/-- Opening the remaining cursor opens the whole type. -/
theorem Binders.append (h : Binders annotations Γ raw shared t xs ds y)
    (rest : Opens annotations Γ raw (shared - xs.length) y xs' ds' z) :
    Opens annotations Γ raw shared t (xs ++ xs') (ds ++ ds') z := by
  induction h generalizing xs' ds' with
  | nil => exact rest
  | @snoc xs ds y A X B body d prior head stripped annotation typed fresh scope closed inst ih =>
    rw [List.append_assoc, List.append_assoc]
    refine ih (xs' := .fvar d X :: xs') (ds' := A :: ds')
      (.pi head (fun h => stripped (by omega)) annotation typed fresh scope closed inst ?_)
    simpa only [List.length_append, List.length_singleton, Nat.sub_add_eq] using rest

/-- The rule's telescope is the relation of the family rules once every
shared parameter has its binder. -/
theorem Binders.opens (h : Binders annotations Γ raw shared t xs ds z) (closed : z.lbr = 0)
    (all : shared ≤ xs.length) : Opens annotations Γ raw shared t xs ds z := by
  have rest : Opens annotations Γ raw (shared - xs.length) z [] [] z := by
    rw [Nat.sub_eq_zero_of_le all]
    exact .nil z closed
  simpa only [List.append_nil] using h.append rest

end VLean.K.Family.Tele
