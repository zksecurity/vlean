/- Rules and guards for projection reduction and typing. These mirror
rule/projection.rs in the core rule set of Rust PR #62. -/
import Spec.Rules.ProjectionRows
import Spec.Rules.InductiveStructural

set_option autoImplicit false
namespace VLean.Core

-- the constructor belongs to an unindexed one-constructor family at ordinal zero,
-- is saturated and has the family's universe arity. Indexed projections are a known restriction.
-- Rule::projection_reduction, red-proj and red-proj-string.
def projectionFieldCondition (ds : ProjectionRows.Declarations) (c j np nf : Nat)
    (us : List Level) (args : List Expr) : Prop := j = 0 ∧ (∃ flag, ds.indData c np 0 1 flag) ∧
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
def projectionTypeCondition (s : Environment) (infer red : Expr → Expr → Prop)
    (c i : Nat) (kt : Expr) (us : List Level) (params indices : List Expr) : Prop :=
  -- the table laws cover unindexed structures. The kernel also accepts hand-built indexed projections.
  indices = [] ∧ ∃ ft p count u,
    -- authenticate the family former at the universe arity of its instance.
    s.constType c us.length ft p ∧
    -- data projections need a syntactic former sort; proof fields can use the opened telescope.
    ((PiTail ft count (.sort u) ∧ u.isZero = false) ∨ ProjectionGuard infer red kt us params.length i)

end VLean.Core

namespace VLean.Core.ProjectionRows
open VLean.Core

-- Projection typing checks the universe count, field index, constructor ordinal,
-- family spine, and number of fields before the selected one. LInstS substitutes
-- into the constructor template. The selected grade types the major and an optional
-- reduction exposes the family. Provider q supplies both the field count in CtorData
-- and the template in ConstType. Result walks earlier binders to the selected type.
def TypeRow (env : Environment) (ds : Declarations) (typing infer red : Expr → Expr → Prop)
    (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted : Expr) (k nf q : Nat) (recFlag : Nat) (us : List Level)
    (params indices fields : List Expr), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧ Spine family (.const c us) (params ++ indices) ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    ds.indData c params.length indices.length 1 recFlag ∧ ds.ctorData k params.length nf q ∧
    env.constType k us.length ctorTy q ∧ Result infer red c x family shifted (params ++ fields) params.length out ∧
    projectionTypeCondition env infer red c i ctorTy us params indices

-- Rule::projection_reduction selects a field from the saturated constructor.
def FieldRow (ds : Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf j q : Nat) (us : List Level) (args : List Expr), ds.ctorData k np nf q ∧
    i < nf ∧ ds.ctorOf k c j ∧ Spine major (.const k us) args ∧ Get args (np + i) out ∧ projectionFieldCondition ds c j np nf us args

inductive ReductionKind where
  | field | string

inductive Reduction (ds : Declarations) (red : Expr → Expr → Prop) (expansion : String → Expr → Prop) :
    ReductionKind → Expr → Expr → Prop where
  -- rule/projection.rs Rule::projection_reduction(false), rule.rs Rule::conclusion
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ red x major)
      (row : FieldRow ds c i major out) (closed : closedPair (.proj c i x) out) :
      Reduction ds red expansion .field (.proj c i x) out
  -- rule/projection.rs Rule::projection_reduction(true), rule/string.rs Rule::string_major, rule.rs Rule::conclusion
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (s : String)
      (literal : x = .strLit s ∨ red x (.strLit s)) (expand : expansion s expanded)
      (step : expanded = major ∨ red expanded major) (row : FieldRow ds c i major out)
      (closed : closedPair (.proj c i x) out) : Reduction ds red expansion .string (.proj c i x) out

end VLean.Core.ProjectionRows

namespace VLean.Core
abbrev ProjectionType := ProjectionRows.TypeRow
end VLean.Core
