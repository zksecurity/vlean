/-
Structure eta, field-list and unit-like equality rows.
Rust: rule/structure.rs Rule::eta_fields, Rule::structure_constructor, Rule::eta_data,
Rule::eta_major and Rule::structure_equality; rule.rs Rule::equality("unit").
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Declaration lookups and recursive judgments are parameters. Fields decode in prefix
order. Required and optional identifier equalities compare decoded terms: exact
field comparison allows different identifiers for the same projection.
Core.Recursive.Row places these comparisons on the shared DefEq bus. The strengthened
structure and unit rules can occur inside typing derivations under the agreements in CoreSoundness.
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

inductive EtaMajorWith (arity : Nat → List Level → Prop) (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) : Expr → Expr → Prop where
  -- rule/structure.rs Rule::eta_major
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : Constructor ds b ind k us params fields) (head : Spine family (.const ind us) params)
      (type : infer a ty) (step : ty = family ∨ red ty family)
      (projections : EtaFields eq ind a true fields) (data : EtaData infer red family) (checkedArity : arity ind us) :
      EtaMajorWith arity ds eq infer red a b

abbrev EtaMajor := EtaMajorWith (fun _ _ => True)

def DeltaFree (env : Environment) (e : Expr) : Prop :=
  ∃ (h : Expr) (args : List Expr), Spine e h args ∧ deltaFreeHead env.observations h

abbrev HeadCondition := Expr → Nat → List Level → List Expr → Prop

inductive EqualityKind where
  | struct | unit

inductive EqualityWith (headCondition : HeadCondition) (unitCondition : Expr → Expr → Prop) (env : Environment) (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) (normal : Expr → Nat → Prop) : EqualityKind → Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : infer a ta) (rightType : infer b tb) (types : ta ≠ tb → eq ta tb strict)
      (projections : EtaFields eq ind a false fields) (leftNormal : normal a 2) (rightNormal : normal b 2)
      (checkedHead : headCondition ta ind us params)
      (output : DefEqOutput a b strict mode) : EqualityWith headCondition unitCondition env ds eq infer red normal .struct a b mode
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : infer a ty) (step : ty = family ∨ red ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : infer b other) (types : family ≠ other → eq family other strict)
      (leftNormal : normal a 2) (rightNormal : normal b 2)
      (checkedUnit : unitCondition b other)
      (output : DefEqOutput a b strict mode) : EqualityWith headCondition unitCondition env ds eq infer red normal .unit a b mode

abbrev Equality := EqualityWith (fun _ _ _ _ => True) (fun _ _ => True)

end VLean.Core.StructureRows
