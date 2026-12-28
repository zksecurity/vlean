/-
Sanity check for Proof/J/Key.lean. With the production pins, the key AIR
accepts a row for each child depth that key_sound allows, so none of its
three cases is vacuous.
-/
import Proof.J.Key

set_option autoImplicit false
namespace VLean.J
open Swirl EndToEnd

/-- The selectors j and u of the row for a child of this depth. -/
private def selectors : Depth → List F
  | .zero => [1, 0]
  | .one => [0, 1]
  | .two => [0, 0]

/-- A trace of one row, for the child in slot 0 of a join of depth `d`. -/
private def keyRow (d e : Depth) : Frame :=
  let cur := ([0, 1, 0] ++ selectors e ++ e.profile Generated.concretePin).toArray
  ⟨cur, cur, (d.profile Generated.concretePin).toArray, true, true⟩

private def accepted (d e : Depth) : Bool :=
  match row Generated.air0 #[] (keyRow d e) with
  | none => false
  | some out => out.contains
      ((35, [0, 3, 0, 0] ++ (Generated.concretePin e.dag).cache.toList), -1)

theorem key_accepts : ∀ d : Depth, ∀ e ∈ d.children, ∃ (r : Frame) (out : List Event),
    r.pv = (d.profile Generated.concretePin).toArray ∧
    row Generated.air0 #[] r = some out ∧
    J0.Received out 35 ([0, 3, 0, 0] ++ (Generated.concretePin e.dag).cache.toList) := by
  have check : ∀ d : Depth, ∀ e ∈ d.children, accepted d e = true := by
    intro d
    cases d <;> decide +kernel
  intro d e he
  have h := check d e he
  unfold accepted at h
  split at h
  · contradiction
  · next out hr => exact ⟨keyRow d e, out, rfl, hr, by simpa [J0.Received] using h⟩

end VLean.J
