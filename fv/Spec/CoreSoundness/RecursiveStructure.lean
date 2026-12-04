import Spec.Rules.Recursive
import Spec.CoreSoundness.Structure

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact)

inductive ParameterPairs (eq : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : ParameterPairs eq [] []
  | cons {x y : Expr} {xs ys : List Expr} (head : x ≠ y → eq x y) (tail : ParameterPairs eq xs ys) :
      ParameterPairs eq (x :: xs) (y :: ys)

inductive StructureStep (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : Core.Recursive.Infer facts a ta) (rightType : Core.Recursive.Infer facts b tb) (types : ta ≠ tb → Core.Recursive.DefEq facts ta tb strict)
      (projections : EtaFields (Core.Recursive.DefEq facts) ind a false fields) (leftNormal : Core.Recursive.Normal facts a 2) (rightNormal : Core.Recursive.Normal facts b 2)
      -- added: the inferred type of a well-typed structure major reduces to its family head.
      (reduceType : ta = family ∨ Core.Recursive.Red facts ta family)
      -- added: a typed structure major reduces to its family with its own parameters and levels.
      (vs : List Level) (ps : List Expr) (familyHead : Spine family (.const ind vs) ps)
      -- added: both instances have the family declaration's universe arity.
      (arity : vs.length = ds.universeCount ind)
      -- added: kernel conversion compares equivalent universe instances, including reordered maxima.
      (levels : us = vs ∨ LevelEqArray us vs)
      -- added: compare the two parameter lists by conversion; honest instantiations need not be identical.
      (arguments : ParameterPairs (fun x y => Core.Recursive.DefEq facts x y strict) params ps)
      (output : DefEqOutput a b strict mode) : StructureStep env ds facts (.defeq a b mode)
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : Core.Recursive.Infer facts a ty) (step : ty = family ∨ Core.Recursive.Red facts ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : Core.Recursive.Infer facts b other) (types : family ≠ other → Core.Recursive.DefEq facts family other strict)
      (leftNormal : Core.Recursive.Normal facts a 2) (rightNormal : Core.Recursive.Normal facts b 2)
      -- added: a well-typed unit-like structure value cannot be a lambda at a Pi type.
      (typedLambda : b.isLam = true → other.isPi = true → Core.Recursive.Check facts b other)
      (output : DefEqOutput a b strict mode) : StructureStep env ds facts (.defeq a b mode)

end VLean.CoreSoundness.Recursive
