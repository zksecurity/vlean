import Proof.Families.NestedWrapperCompare
import Proof.Families.NestedHeadCompare
import Proof.Families.NestedTermInference

/-!
# The finite positive comparison: level equivalence and authenticated wrapper pairs

`termCmp` relates two types when they differ only at the levels of their sorts (`levelCmp`), or when
one is a rigid type `T` and the other an authenticated parameter wrapper `c.{ℓ} T x` of it, in either
orientation (`wrapCmp`). It is reflexive and sound for the checker's definitional equality at the
verified mode and either eagerness (`termCmp_sound`), which is exactly what `TermInfer` needs to run.
The wrapper lookup (`WrapperDef`) and the rigid shape (`TRigid`) are finite positive facts; nothing
here runs the checker.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTermComparison
open VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedLevelInference
  VLean.FamilySoundness.NestedWrapperCompare
open ConLeche

/-- A rigid type and an authenticated wrapper of it, in either orientation. -/
def wrapCmp : Cmp := fun env d a b =>
  ∃ (c u : ConLeche.Name) (S : ConLeche.Expr) (ℓ : ConLeche.Level) (T x : ConLeche.Expr),
    WrapperDef env c u S ∧ TRigid env d T ∧
      ((a = T ∧ b = wrap c ℓ T x) ∨ (a = wrap c ℓ T x ∧ b = T))

/-- Two terms that head-reduce (beta, zeta, under an application spine) to one rigid type, one of
them read as a non-proof by the head data. -/
def headCmp : Cmp := fun env d a b =>
  ∃ T : ConLeche.Expr, TRigid env d T ∧
    VLean.FamilySoundness.NestedHeadReduction.HeadSteps a T ∧
    VLean.FamilySoundness.NestedHeadReduction.HeadSteps b T ∧
    (notProofFast env.find? env.findTable? a || notProofFast env.find? env.findTable? b) = true

/-- Level equivalence, a wrapper pair, or a shared head-reduct. -/
def termCmp : Cmp := fun env d a b => (levelCmp env d a b ∨ wrapCmp env d a b) ∨ headCmp env d a b

theorem termCmp_refl (env : ConLeche.Env) (d : Nat) (x : ConLeche.Expr) : termCmp env d x x :=
  Or.inl (Or.inl (levelCmp_refl env d x))

theorem levelCmp_le_termCmp (env : ConLeche.Env) (d : Nat) (a b : ConLeche.Expr)
    (h : levelCmp env d a b) : termCmp env d a b := Or.inl (Or.inl h)

theorem strictCmp_le_termCmp (env : ConLeche.Env) (d : Nat) (a b : ConLeche.Expr)
    (h : strictCmp env d a b) : termCmp env d a b :=
  Or.inl (Or.inl (strictCmp_le_levelCmp env d a b h))

theorem wrapCmp_sound : CmpSound .verified wrapCmp := by
  intro env d a b ⟨c, u, S, ℓ, T, x, wd, hT, h⟩ eager
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (isDefEqCore_wrapper wd ℓ x eager hT).1
  · exact (isDefEqCore_wrapper wd ℓ x eager hT).2

/-- **The comparison is sound for the verified checker**, at either eagerness. -/
theorem termCmp_sound : CmpSound .verified termCmp := by
  intro env d a b h eager
  rcases h with (h | h) | ⟨T, hT, ha, hb, hnp⟩
  · exact levelCmp_sound .verified env d a b h eager
  · exact wrapCmp_sound env d a b h eager
  · exact VLean.FamilySoundness.NestedHeadCompare.isDefEqCore_headSteps eager hT ha hb hnp

/-- **The finite judgment with this comparison is run by the verified checker.** -/
theorem termInfer_termCmp_run :
    VLean.FamilySoundness.NestedInferredStages.TypingRun
      (VLean.FamilySoundness.NestedTermInference.TermInfer termCmp) :=
  VLean.FamilySoundness.NestedTermInference.termInfer_typingRun termCmp_sound

/-- A level-compared derivation is a `termCmp` one. -/
theorem TermInfer.ofLevel {env : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedTermInference.TermInfer levelCmp env d e ty) :
    VLean.FamilySoundness.NestedTermInference.TermInfer termCmp env d e ty :=
  VLean.FamilySoundness.NestedTermInference.TermInfer.mono (levelCmp_le_termCmp) h

end VLean.FamilySoundness.NestedTermComparison
