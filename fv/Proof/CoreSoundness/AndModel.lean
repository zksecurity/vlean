import Proof.CoreSoundness.AndWitness

namespace VLean.CoreSoundness.AndWitness
open ConLeche.Model
attribute [local cbv_eval] Std.HashMap.isEmpty_insert ConLeche.whnfCore_unfold ConLeche.whnf_unfold
  ConLeche.inferTypeCore_unfold ConLeche.inferTypeIO_unfold ConLeche.isDefEqCore_unfold
  ConLeche.Expr.bvarB_eq ConLeche.Expr.fvarB_eq

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
set_option maxHeartbeats 2000000 in
private theorem accepted : ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) [] [block] =
    .ok target := by cbv

theorem modeled (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) :=
  (checkDeclsPure_inv (indTier (V := V)) accepted).nonempty

end VLean.CoreSoundness.AndWitness
