import Proof.EndToEnd.Prelude.Certify

/-! The inductive blocks among the declarations 0 to 157. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000
set_option cbv.maxSteps 200000000
set_option maxHeartbeats 8000000

check_blocks 0 1 2 3 4 5 15 35 37 46 49 53 55 58 64 65 76 84 86 111 113 120 157

end VLean.EndToEnd.Prelude
