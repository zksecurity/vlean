import Proof.Families.NestedUnarySelection
import Proof.Families.NestedRoseLiteralPass

/-!
# The unary apartness at the Rose block's former environment

A member's hole against the container `UserList` applied to it, as a class parameter and a recorded
instantiation's parameter would read: a rigid inequality derived from the stored unary former, both
sides literally typed. This is the shape of a same-container row at another key.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseUnaryApart
open ConLeche VLean.FamilySoundness.NestedUnarySelection VLean.FamilySoundness.NestedRoseLiteralPass
  VLean.FamilySoundness.NestedLiteralInference

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

theorem holeVsList : RigidApart env1 1 X aTy := by
  have found : env1.find? uName = some (.indInfo listInd.1 listInd.2) := listFound
  have ty : listInd.1.type = .forallE (.sort (.succ (.param (.num .anonymous 0)))) (.sort (.succ (.param (.num .anonymous 0)))) := by
    cbv
  exact .holeApp 0 s1 uName [.zero] X listInd.1 listInd.2 _ _ (by omega) (by cbv) found (by decide) (by cbv) ty

theorem holeVsListApart : ParamApart env1 id [X] 1 X aTy := by
  refine .rigid (ta := .sort s1) (tb := .sort s1) (by cbv) (by cbv) (by cbv) (by cbv) (by cbv) ?_ ?_ ?_
  · exact .fvar 1 0 _ (by omega)
  · exact literalType_sound (fuel := 128) (by cbv)
  · exact holeVsList

end VLean.FamilySoundness.NestedRoseUnaryApart
