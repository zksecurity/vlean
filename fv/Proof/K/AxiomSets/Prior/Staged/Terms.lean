import Proof.K.History.Closure.Closing
import Proof.TermAdmission.PublicSupport

/-! Closing a telescope adds and removes no reference. A term is closed over
exact locals, so its references are those of the body and of the binder
annotations. `Closure/Closing.lean` shows this for `Kept`, which ignores the
owner of a projection. Here the owners are included. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Prior.Staged
open VLean.Core VLean.Core.Families
open TermAdmission (References)

variable {P : Nat → Prop} {e t out : Expr} {xs : List Expr}

/-- A reference condition includes the owners of projections, `Kept` does not. -/
theorem kept_of_references (h : References P e) : CoreSoundness.Locality.Kept P e := by
  induction e <;> simp_all [References, CoreSoundness.Locality.Kept]

theorem references_abs {d i : Nat} (h : Abs e xs d i t) (refs : References P e) :
    References P t := by
  induction h <;> (try simp only [References] at *) <;> grind

theorem references_before_abs {d i : Nat} (h : Abs e xs d i t) (refs : References P t)
    (binders : ∀ x ∈ xs, References P x) : References P e := by
  induction h with
  | abs_hit _ _ _ _ _ _ _ entry =>
    exact binders _ (List.mem_of_getElem? (CoreSoundness.lookupExpr entry))
  | _ => (try simp only [References] at *) <;> grind

theorem references_apps : References P (apps e xs) ↔ References P e ∧ ∀ x ∈ xs, References P x := by
  induction xs generalizing e with
  | nil => simp [apps]
  | cons a xs ih =>
    rw [show apps e (a :: xs) = apps (.app e a) xs from rfl, ih]
    simp [References, and_assoc]

/-- A closed product bounds its body and every binder. -/
theorem references_before_pi (close : ClosePi Abs e xs out) (refs : References P out) :
    References P e ∧ ∀ x ∈ xs, References P x := by
  induction close with
  | close_pi_nil => exact ⟨refs, by simp⟩
  | close_pi_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    obtain ⟨⟨annotation, body⟩, before⟩ := ih refs
    have last : References P (.fvar d ty) := annotation
    refine ⟨references_before_abs ab body (by simpa using last), fun x mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact before x old
    · exact List.mem_singleton.mp new ▸ last

/-- A closed function has the references of its body and of its binders. -/
theorem references_lam (close : CloseLam Abs e xs out) (body : References P e)
    (binders : ∀ x ∈ xs, References P x) : References P out := by
  induction close with
  | close_lam_nil => exact body
  | close_lam_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    exact ih ⟨binders (.fvar d ty) (List.mem_append_right _ List.mem_cons_self), references_abs ab body⟩
      fun x mem => binders x (List.mem_append_left _ mem)

/-- A recursive call closes the arguments and indices of its hypothesis, with
the recursor in place of the motive. -/
theorem references_call {motive recApplied x hypType call : Expr} {indices args : List Expr}
    (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
    (recur : CloseLam Abs (.app (apps recApplied indices) (apps x args)) args call)
    (type : References P hypType) (head : References P recApplied) : References P call := by
  obtain ⟨⟨motiveApp, field⟩, binders⟩ := references_before_pi hyp type
  exact references_lam recur ⟨references_apps.mpr ⟨head, (references_apps.mp motiveApp).2⟩, field⟩
    binders

/-- A computation rule mentions only its prefix and its calls. The fields and
the hypotheses are binders of the minor premise, which is in the prefix. -/
theorem references_rule {pre fields hyps calls : List Expr} {result minorType rhs : Expr} {depth : Nat}
    (binders : ∀ x ∈ pre, References P x) (member : .fvar depth minorType ∈ pre)
    (type : ClosePi Abs result (fields ++ hyps) minorType)
    (recursion : (∀ h ∈ hyps, References P h) → ∀ x ∈ calls, References P x)
    (body : CloseLam Abs (apps (apps (.fvar depth minorType) fields) calls) (pre ++ fields) rhs) :
    References P rhs := by
  have minor := binders _ member
  have vars := (references_before_pi type minor).2
  have own := fun x mem => vars x (List.mem_append_left _ mem)
  refine references_lam body (references_apps.mpr ⟨references_apps.mpr ⟨minor, own⟩, ?_⟩) ?_
  · exact recursion fun h mem => vars h (List.mem_append_right _ mem)
  · exact fun x mem => (List.mem_append.mp mem).elim (binders x) (own x)

end VLean.K.AxiomSets.Prior.Staged
