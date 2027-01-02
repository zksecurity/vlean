import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Points
import Proof.K.History.Batch

/-! The binding premise of the point theorems is satisfiable: every setup binds a
point with the reserved name to each of the seventeen pinned addresses, and
this point passes the check in a history that recognizes all slots. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open K.Point (Binding)
open Pins (Index label)

/-- The declaration nodes are definitions without universe parameters, except
for `Quot.sound`, which is an axiom with one. -/
private def shape (n : Nat) : Bool :=
  match opening n with
  | some [h, _, _, _] => decide (SetupData.literals[h]? = some #address![49, 0, 0, 0])
  | some [h, _, _] => decide (SetupData.literals[h]? = some #address![48, 1, 0, 0])
  | _ => false

set_option maxRecDepth 100000 in
private theorem shapes : (points.all fun i => shape (addressNode i)) = true := by
  decide +kernel

variable {params : Array F} {log : J0.Log}

attribute [local irreducible] opening

theorem point_exists (setup : K.History.Setup params log) (slot : J0.Digest → Nat) {i : Index}
    (point : i ∈ points) : ∃ q : Point,
      Binding log (Judgment.references log slot) (addressPin params i) q ∧ q.name = label i := by
  obtain ⟨arena, replay⟩ := setup.replay
  rw [(pinDigests_of_replay replay i.isLt).2]
  have ok := List.all_eq_true.mp shapes i point
  generalize addressNode i = n at ok
  let read (t : Nat) :=
    Expressions.readDigest log (Judgment.references log slot) (arena t).toList
  unfold shape at ok
  split at ok
  · next h l t b found =>
    unfold opening at found
    have logged := preimage_logged replay found
    simp only [List.map_cons, List.map_nil, replay.literal h _ (of_decide_eq_true ok)] at logged
    exact ⟨⟨slot (arena n).toList, label i, 0, read t, .definition (read b)⟩,
      ⟨rfl, 0, _, _, [(arena b).toList], logged, rfl, rfl, rfl⟩, rfl⟩
  · next h l t found =>
    unfold opening at found
    have logged := preimage_logged replay found
    simp only [List.map_cons, List.map_nil, replay.literal h _ (of_decide_eq_true ok)] at logged
    exact ⟨⟨slot (arena n).toList, label i, 1, read t, .axiomDecl⟩,
      ⟨rfl, 1, _, _, [], logged, rfl, rfl, rfl⟩, rfl⟩
  · cases ok

end VLean.EndToEnd.ReservedPoints
