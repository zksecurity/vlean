import Spec.CoreSoundness.Projection
import Spec.Rules.StructureRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows

structure StructureAgreement (ds : ProjectionRows.Declarations) (names : Names)
    (env : ConLeche.Env) : Prop where
  -- IndData with one constructor, no indices and recursion flag zero enables structure eta.
  etaFlag : ∀ c np, ds.indData c np 0 1 0 → ∀ cv caps,
    env.find? (names.constant c) = some (.indInfo cv caps) → caps.eta = true

inductive StructureEquality (env : Environment) (ds : ProjectionRows.Declarations) : Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : Infer env a ta) (rightType : Infer env b tb) (types : ta ≠ tb → DefEq env ta tb strict)
      (projections : EtaFields (DefEq env) ind a false fields) (leftNormal : Normal env a 2) (rightNormal : Normal env b 2)
      -- added: expose the inferred type of the non-constructor side.
      (reduceType : ta = family ∨ Red env ta family)
      -- added: match its family, levels and parameters against the constructor spine.
      (familyHead : Spine family (.const ind us) params)
      -- added: check the family slot's universe arity.
      (arity : us.length = ds.universeCount ind)
      (output : DefEqOutput a b strict mode) : StructureEquality env ds a b mode
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : Infer env a ty) (step : ty = family ∨ Red env ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : Infer env b other) (types : family ≠ other → DefEq env family other strict)
      (leftNormal : Normal env a 2) (rightNormal : Normal env b 2)
      -- added: a lambda at a Pi type needs full typing for unit comparison.
      (typedLambda : b.isLam = true → other.isPi = true → Check env b other)
      (output : DefEqOutput a b strict mode) : StructureEquality env ds a b mode

end VLean.CoreSoundness
