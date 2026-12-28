import Proof.EndToEnd.Prelude.Certify

/-! The inductive blocks among the declarations 190 to 298. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000
set_option cbv.maxSteps 200000000
set_option maxHeartbeats 8000000

check_blocks 190 192 203 229 231 258 278 279 283 298

end VLean.EndToEnd.Prelude
