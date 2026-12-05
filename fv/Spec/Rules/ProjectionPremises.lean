/- Guards for projection reduction and typing. These mirror
rule/projection.rs in the core rule set of Rust PR #62. -/
import Spec.Rules.ProjectionRows
import Spec.Rules.InductiveStructural

set_option autoImplicit false
namespace VLean.Core

-- the constructor belongs to an unindexed one-constructor family at ordinal zero,
-- is saturated and has the family's universe arity. Indexed projections are a known restriction.
-- Rule::projection_reduction, red-proj and red-proj-string.
def projectionFieldCondition (ds : ProjectionRows.Declarations) : ProjectionRows.FieldCondition :=
  fun c j np nf us args => j = 0 ∧ (∃ flag, ds.indData c np 0 1 flag) ∧
    args.length = np + nf ∧ us.length = ds.universeCount c

-- Open a declaration telescope at its own parameters, assigning fresh indices from d.
-- Rule::field_prefix, field-prefix-start, -param, -proof and -independent.
inductive OpenProjectionBinders : Nat → Nat → Expr → Expr → Prop where
  | done (d : Nat) (t : Expr) : OpenProjectionBinders 0 d t t
  | bind (k d : Nat) (a b opened out : Expr) (step : Inst b [.fvar d a] 0 opened)
      (rest : OpenProjectionBinders k (d + 1) opened out) :
      OpenProjectionBinders (k + 1) d (.pi a b) out

-- All parameter and field indices below np+j are available when checking field j.
-- a Prop projection may certify the selected field and each earlier dependent field
-- at fresh locals. Admission checks each field domain there; its sort level depends only on
-- the universe parameters. The kernel tests that level for normalized zero.
-- Rule::projection_guard, projection-guard-fields.
def ProjectionGuard (infer red : Expr → Expr → Prop) (ctorTy : Expr) (us : List Level)
    (np i : Nat) : Prop :=
  ∃ raw, LInst ctorTy us raw ∧ ∀ j, j ≤ i → ∃ a b,
    OpenProjectionBinders (np + j) 0 raw (.pi a b) ∧
    ((j = i ∨ b.lbr ≠ 0) → ProjectionRows.SortFlag infer red a true)

-- Rule::projection_type and Rule::projection_guard, check-proj, infer-proj and projection-guard-former.
def projectionTypeCondition (s : Environment) (infer red : Expr → Expr → Prop) :
    ProjectionRows.TypeCondition := fun c i kt us params indices =>
  -- the table laws cover unindexed structures. The kernel also accepts hand-built indexed projections.
  indices = [] ∧ ∃ ft p count u,
    -- authenticate the family former at the universe arity of its instance.
    s.constType c us.length ft p ∧
    -- data projections need a syntactic former sort; proof fields can use the opened telescope.
    ((PiTail ft count (.sort u) ∧ u.isZero = false) ∨ ProjectionGuard infer red kt us params.length i)

abbrev ProjectionType (s : Environment) (ds : ProjectionRows.Declarations) (typing infer red : Expr → Expr → Prop) :=
  ProjectionRows.TypeRowWith (projectionTypeCondition s infer red) s ds typing infer red

end VLean.Core
