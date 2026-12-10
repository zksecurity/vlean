/-
Structure eta expansion and its field and constructor tests.
Rust: rule/structure.rs Rule::eta_fields, Rule::structure_constructor, Rule::eta_data,
Rule::eta_major and Rule::structure_equality; rule.rs Rule::equality("unit").
Rule::parameter_pairs is mirrored by ParameterPairs in Judgments.lean.
Inspected at commit 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.
Declaration lookups and recursive judgments are parameters. Fields decode in prefix
order. Required and optional identifier equalities compare decoded terms: exact
field comparison allows different identifiers for the same projection.
Judgments defines structure and unit comparison in StructureStep. Both can occur
inside typing derivations under the agreements in CoreSoundness.
-/
import Spec.Rules.ProjectionRows
set_option autoImplicit false
namespace VLean.Core.StructureRows
open ProjectionRows

inductive EtaFields (eq : Expr → Expr → Bool → Prop) (ind : Nat) (a : Expr) (exact : Bool) :
    List Expr → Prop where
  -- rule/structure.rs Rule::eta_fields(true) for "fields-nil"
  | eta_fields_nil : EtaFields eq ind a exact []
  -- rule/structure.rs Rule::eta_fields(false) for "fields-snoc", defeq_optional in eager mode
  | eta_fields_snoc (p : List Expr) (v : Expr) (previous : EtaFields eq ind a exact p)
      (same : exact = true → Expr.proj ind p.length a = v)
      (field : Expr.proj ind p.length a ≠ v → eq (.proj ind p.length a) v true) :
      EtaFields eq ind a exact (p ++ [v])

-- structure_constructor consumes the only constructor of an unindexed nonrecursive family.
def Constructor (ds : Declarations) (b : Expr) (ind k : Nat) (us : List Level)
    (params fields : List Expr) : Prop :=
  Spine b (.const k us) (params ++ fields) ∧ ds.ctorOf k ind 0 ∧
  ds.indData ind params.length 0 1 0 ∧ ∃ q, ds.ctorData k params.length fields.length q

inductive EtaData (infer red : Expr → Expr → Prop) : Expr → Prop where
  -- rule/structure.rs Rule::eta_data, rule/projection.rs Rule::projection_sort(false)
  | eta_data (family : Expr) (nonProp : SortFlag infer red family false) : EtaData infer red family

inductive EtaExpansion (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) : Expr → Expr → Prop where
  -- rule/structure.rs Rule::eta_major
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : Constructor ds b ind k us params fields) (head : Spine family (.const ind us) params)
      (type : infer a ty) (step : ty = family ∨ red ty family)
      (projections : EtaFields eq ind a true fields) (data : EtaData infer red family) (checkedArity : us.length = ds.universeCount ind) :
      EtaExpansion ds eq infer red a b


def DeltaFree (env : Environment) (e : Expr) : Prop :=
  ∃ (h : Expr) (args : List Expr), Spine e h args ∧ deltaFreeHead env h

inductive EqualityKind where
  | struct | unit

end VLean.Core.StructureRows
