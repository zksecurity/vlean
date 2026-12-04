import Spec.Rules.ProjectionRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- Open a declaration telescope at its own parameters, assigning fresh indices from d.
inductive OpenProjectionBinders : Nat → Nat → Expr → Expr → Prop where
  | done (d : Nat) (t : Expr) : OpenProjectionBinders 0 d t t
  | bind (k d : Nat) (a b opened out : Expr) (step : Inst b [.fvar d a] 0 opened)
      (rest : OpenProjectionBinders k (d + 1) opened out) :
      OpenProjectionBinders (k + 1) d (.pi a b) out

-- All parameter and field indices below np+j are available when checking field j.
-- added: a Prop projection may certify the selected field and each earlier dependent field
-- at fresh locals. Admission checks each field domain there; its sort level depends only on
-- the universe parameters. The kernel tests that level for normalized zero.
def ProjectionGuard (infer red : Expr → Expr → Prop) (ctorTy : Expr) (us : List Level)
    (np i : Nat) : Prop :=
  ∃ raw, LInst ctorTy us raw ∧ ∀ j, j ≤ i → ∃ a b,
    OpenProjectionBinders (np + j) 0 raw (.pi a b) ∧
    ((j = i ∨ b.lbr ≠ 0) → ProjectionRows.SortFlag infer red a true)

end VLean.CoreSoundness
