import Proof.Families.NestedPublicBridge
import ConLeche.Verify.InstLevels

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicBridge
open ConLeche (CheckM FEnv)

private theorem piResult_instantiate1_sort {e : ConLeche.Expr} {s : ConLeche.Level}
    (sort : e.piResult = .sort s) (x : ConLeche.Expr) (k : Nat) :
    (e.instantiate1 x k).piResult = .sort s := by
  induction e generalizing k with
  | forallE _ _ _ ih => exact ih sort (k+1)
  | sort u => exact sort
  | _ => simp [ConLeche.Expr.piResult] at sort

/-- Removing type parameters does not change a syntactically exposed
result sort. The other argument of the induction is the residual type
actually used by the outside-major reading. -/
theorem instPisWith_piResult_sort {T U : ConLeche.Expr} {s : ConLeche.Level} {args : List ConLeche.Expr}
    (sort : T.piResult = .sort s) (inst : ConLeche.instPisWith args T = some U) :
    U.piResult = .sort s := by
  induction args generalizing T with
  | nil => exact Option.some.inj inst ▸ sort
  | cons a xs ih =>
    cases T with
    | forallE _ body =>
      exact ih (piResult_instantiate1_sort (e := body) sort a 0) inst
    | _ => exact nomatch inst

private theorem piBinders_result_eq (e : ConLeche.Expr) : e.piBinders.2 = e.piResult := by
  induction e <;> simp_all [ConLeche.Expr.piBinders,ConLeche.Expr.piResult]

/-- If the stored outside former has a literal terminal sort, Q1 reads its
unsimplified level substitution. No definitional equality of type
expressions is required for this calculation. -/
theorem targetOutsideInst_of_sort {fe : FEnv} {ind : ConLeche.Name}
    {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps} {ls : List ConLeche.Level}
    {ds : List ConLeche.Expr} {s : ConLeche.Level} {U : ConLeche.Expr}
    (found : fe.find? ind = some (.indInfo cv caps)) (sort : cv.type.piResult = .sort s)
    (inst : ConLeche.instPisWith ds (cv.type.instantiateLevelParams cv.levelParams ls) = some U) :
    ConLeche.targetOutsideInst (m := CheckM) (ConLeche.pureOps .verified) fe ind ls ds =
      .ok (U.piBinders.1.length, s.subst cv.levelParams ls) := by
  have read : ConLeche.formerDefHeaded cv = false := by
    simp [ConLeche.formerDefHeaded,ConLeche.formerResSort,sort]
  have shifted : (cv.type.instantiateLevelParams cv.levelParams ls).piResult =
      .sort (s.subst cv.levelParams ls) := by
    rw [ConLeche.Expr.piResult_instantiateLevelParams,sort]; rfl
  have res := instPisWith_piResult_sort shifted inst
  simp [ConLeche.targetOutsideInst,found,ConLeche.familyTelescope,read,inst,
    piBinders_result_eq,res,bind,Except.bind,pure,Except.pure]

end VLean.FamilySoundness.NestedPublicBridge
