import Proof.J.Boundary
import Proof.J0.Examples

set_option autoImplicit false
namespace VLean.J.Examples
open Swirl
open J0.Examples (setup)

private def child (depth : Depth) (roots : J0.Roots) : J0.Child :=
  ⟨depth.profile Generated.concretePin, roots, (Generated.concretePin depth.dag).cache.toList,
    (Generated.concretePin depth.key).preHash.toList⟩

private def keyRow (slot : F) (depth : Depth) : Array F :=
  let selectors : List F := match depth with
    | .zero => [1, 0]
    | .one => [0, 1]
    | .two => [0, 0]
  ([slot, 1, 0] ++ selectors ++ depth.profile Generated.concretePin).toArray

/-- A depth-one join accepts a J0 child and performs unary Replace. -/
theorem accepted_unary :
    ∃ (a : J0.Child) (witness : List (Option Trace)),
      a.roots = J0.Examples.Replace.a.roots ∧
      Authenticated Generated.concretePin .zero a ∧
      Accepted setup J0.Examples.Replace.log Generated.concretePin .one a none
        J0.Examples.Replace.parent J0.Examples.Replace.heights witness J0.Examples.Replace.stock ∧
      setup.Logged J0.Examples.Replace.log ∧ ¬ J0.Bad J0.Examples.Replace.log := by
  let a := child .zero J0.Examples.Replace.a.roots
  let witness := some #[keyRow 0 .zero] :: J0.Examples.Replace.witness.drop 1
  refine ⟨a, witness, rfl, ⟨rfl, rfl, rfl⟩, ?_, J0.Examples.Replace.logged,
    J0.Examples.Replace.not_bad⟩
  obtain ⟨size, _, _, _, parent, limit, stock, _⟩ := J0.Examples.Replace.accepted
  refine ⟨size, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, by simp, parent, limit, stock,
    sat_of_check ?_⟩
  decide +kernel

/-- A depth-two join accepts one child from each of its allowed depths
in the same binary Replace trace. -/
theorem accepted_binary :
    ∃ (a b : J0.Child) (witness : List (Option Trace)),
      a.roots = J0.Examples.Replace2.a.roots ∧ b.roots = J0.Examples.Replace2.c.roots ∧
      Authenticated Generated.concretePin .one a ∧
      Authenticated Generated.concretePin .two b ∧
      Accepted setup J0.Examples.Replace2.log Generated.concretePin .two a (some b)
        J0.Examples.Replace2.parent J0.Examples.Replace2.heights witness J0.Examples.Replace2.stock ∧
      setup.Logged J0.Examples.Replace2.log ∧ ¬ J0.Bad J0.Examples.Replace2.log := by
  let a := child .one J0.Examples.Replace2.a.roots
  let b := child .two J0.Examples.Replace2.c.roots
  let witness := some #[keyRow 0 .one, keyRow 1 .two] :: J0.Examples.Replace2.witness.drop 1
  refine ⟨a, b, witness, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_,
    J0.Examples.Replace2.logged, J0.Examples.Replace2.not_bad⟩
  obtain ⟨size, _, _, _, parent, limit, stock, _⟩ := J0.Examples.Replace2.accepted
  refine ⟨size, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, parent, limit, stock, sat_of_check ?_⟩
  · intro c hc
    obtain rfl := Option.some.inj (Option.mem_def.mp hc)
    exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  · decide +kernel

end VLean.J.Examples
