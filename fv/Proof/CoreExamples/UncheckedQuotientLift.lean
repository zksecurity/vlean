/- A semantic diagnostic for omitting the representative premise of Quot.lift. -/
import Proof.CoreSoundness.WitnessData.QuotientLift

set_option autoImplicit false
namespace VLean.Core.Examples.Lift
def major : Expr := [carrier, relation, propSort].foldl Expr.app (.const 1 [.zero])
def call : Expr :=
  [carrier, relation, propSort, fn, proofArg, major].foldl Expr.app (.const 0 [.zero, .succ .zero])

end VLean.Core.Examples.Lift
