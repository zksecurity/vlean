import Proof.Families.NestedLambdaComparison

/-!
# The stream comparison: the extended comparison, equality, and `λ` telescopes

`streamCmpB env d a b` is the finite positive comparison the generated-versus-stream stage needs: the
two terms are syntactically equal (the checker's own first branch), related by the extended
comparison `cmpExtendedB` (levels, wrapper pairs, head reducts, aliases, `∀` telescopes), or two
`λ`s whose telescope `lamB` accepts at the fixed generous bounds `tf = 4096` (producer fuel and
telescope fuel; both at most the checker's `bindersFuel`). `streamCmp` is the same as a relation and
`streamCmp_sound` shows it sound for the verified checker at either eagerness; the premises are only
the already proved soundness theorems of the parts. Nothing here runs the checker to accept.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedStreamComparison
open ConLeche VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermInference
  VLean.FamilySoundness.NestedExtendedComparison VLean.FamilySoundness.NestedLambdaComparison
  VLean.FamilySoundness.NestedLevelCompare

/-- The fixed generous bound of the producer and of the telescope. -/
def streamFuel : Nat := 4096

/-- **The finite stream comparison.** -/
def streamCmpB (env : Env) (d : Nat) (a b : ConLeche.Expr) : Bool :=
  a == b || cmpExtendedB env d a b ||
    match a, b with
    | .lam t x, .lam t' x' => lamB env streamFuel streamFuel d [] t x t' x'
    | _, _ => false

/-- The comparison as a relation. -/
def streamCmp : Cmp := fun env d a b => streamCmpB env d a b = true

theorem streamCmp_refl (env : Env) (d : Nat) (x : ConLeche.Expr) : streamCmp env d x x := by
  simp [streamCmp, streamCmpB]

theorem extendedCmp_le_stream (env : Env) (d : Nat) (a b : ConLeche.Expr) (h : cmpExtendedB env d a b = true) :
    streamCmp env d a b := by
  simp [streamCmp, streamCmpB, h]

/-- **The stream comparison is sound for the verified checker**, at either eagerness. -/
theorem streamCmp_sound : CmpSound .verified streamCmp := by
  intro env d a b h eager
  unfold streamCmp streamCmpB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [eq_of_beq h]; exact isDefEqCore_refl _ _ _ _ _
  · exact extendedCmp_sound env d a b (cmpExtendedB_sound h) eager
  · cases a <;> cases b <;> simp at h
    exact lamB_run eager h (by unfold streamFuel; omega)

/-- **The finite judgment at the stream comparison is run by the verified checker**, at either
eagerness. -/
theorem termInfer_stream_run {env : Env} {d : Nat} {e ty : ConLeche.Expr} (h : TermInfer streamCmp env d e ty)
    (eager : Bool) : inferTypeCore .verified eager env d e = .ok ty :=
  h.run streamCmp_sound eager

end VLean.FamilySoundness.NestedStreamComparison
