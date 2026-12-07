import Proof.Families.NestedLiteralInference
import ConLeche.Verify.CheckerF

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralInference
open ConLeche

/-- The declaration guards, independently of inference. These are syntax,
name and lookup facts, rather than a run of the declaration checker. -/
structure ConstantSyntax (env : Env) (cv : ConstantVal) : Prop where
  fresh : env.find? cv.name = none
  natOp : natOpName cv.name = false
  reduceOp : reduceOpNames.contains cv.name = false
  sorryAx : sorryAxNameAt cv.name = false
  literal : litShapeOk (.axiomInfo cv) = true
  universes : cv.levelParams.Nodup
  bvars : cv.type.looseBVarsBounded 0 = true
  fvars : cv.type.hasFvar = false
  params : cv.type.allLevelParamsDefined cv.levelParams = true
  resolves : cv.type.constsResolve env = true

private theorem nodup_names {ns : List Name} (h : ns.Nodup) : Name.nodup ns = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.nodup_cons] at h
    simp [Name.nodup,h.1,ih h.2]

/-- Literal typing discharges the inference and sort stages of a constant
check. Only the separate declaration guards remain as syntax facts. -/
theorem checkConstantValF_of_literal {env : Env} {cv : ConstantVal} {u : Level}
    (guards : ConstantSyntax env cv) (typing : LiteralInfer env 0 cv.type (.sort u)) :
    checkConstantValF (pureOps .verified) (mkFEnv env) cv = .ok () := by
  have inference := typing.run .verified false
  have reduce : cv.name ∉ reduceOpNames := by simpa using guards.reduceOp
  simp [checkConstantValF,mkFEnv_find?,guards.fresh,guards.natOp,
    reduce,guards.sorryAx,guards.literal,nodup_names guards.universes,guards.bvars,guards.fvars,
    guards.params,constsResolveF_eq,pureOps,inference,guards.resolves,
    mkFEnv_env,ensureSortCore_eq,whnf_sort,bind,Except.bind,pure,Except.pure]

end VLean.FamilySoundness.NestedLiteralInference
