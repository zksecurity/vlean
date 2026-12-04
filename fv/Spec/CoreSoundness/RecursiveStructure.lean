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

def structureHeadCondition (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : HeadCondition :=
  fun ta ind us params => ∃ family vs ps,
    -- added: a typed major's type reduces to its family with its own parameters and universe instance.
    (ta = family ∨ Core.Recursive.Red facts ta family) ∧ Spine family (.const ind vs) ps ∧
    -- added: well-typed instances have the declared arity and convertible levels and parameters.
    vs.length = ds.universeCount ind ∧ (us = vs ∨ LevelEqArray us vs) ∧
    ParameterPairs (fun x y => ∃ m, Core.Recursive.DefEq facts x y m) params ps

def unitCondition (facts : Fact → Prop) (b other : Expr) : Prop :=
  -- added: a well-typed unit-like structure value cannot be a lambda at a Pi type.
  b.isLam = true → other.isPi = true → Core.Recursive.Check facts b other

end VLean.CoreSoundness.Recursive
