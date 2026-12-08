/- Address fields of point declarations (vlean-hash/src/lib.rs:334–356).
A theorem address commits to its type, not to its proof. -/
import ConLeche.Kernel.Env

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved

inductive PointIdentity where
  | axiomRecord (cv : ConLeche.ConstantVal)
  | theoremRecord (cv : ConLeche.ConstantVal)
  | definitionRecord (cv : ConLeche.ConstantVal) (value : ConLeche.Expr)
  | opaqueRecord (cv : ConLeche.ConstantVal) (value : ConLeche.Expr)

end VLean.Core.Admission.Reserved
