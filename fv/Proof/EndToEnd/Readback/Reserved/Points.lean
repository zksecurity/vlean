import Proof.EndToEnd.Readback.Reserved.Points.History
import Proof.K.History.Quotient.Members

/-! Authentication of `String.ofList`, `Char.ofNat`, the fourteen operations on
`Nat` and `Quot.sound`.

A point bound to one of these pinned addresses has the arity, the type and the
body that the setup transcript commits to, and the kernel compares them with the
generated reserved records. These terms mention other declarations, so the
history must already recognize the names of those declarations.

* `point_matches` takes this as a premise for the mentioned slots.
* `quotSound_matches` needs no such premise: `Eq`, `Quot` and `Quot.mk` are
  protected, so an admitted history recognizes them.
* `point_matches_of_history` needs it only for the unprotected direct dependencies.
* `point_matches_of_blocks` derives it from the labels of the whole closure and
  from the reserved checks of the blocks. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0 Core.Admission TermAdmission
open Core.Families (Context)
open K.History (Assignment Admitted)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open K.Point (Binding)
open Pins (Index Named label)

/-- The indices of the seventeen points among the reserved declarations. -/
def points : List Index := [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
  ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩,
  ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩,
  ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨31, by decide⟩]

def quotSound : Index := ⟨31, by decide⟩

theorem point_labels : points.map label = [
    .str (.str .anonymous "String") "ofList", .str (.str .anonymous "Char") "ofNat",
    .str (.str .anonymous "Nat") "add", .str (.str .anonymous "Nat") "ble",
    .str (.str .anonymous "Nat") "beq", .str (.str .anonymous "Nat") "sub",
    .str (.str .anonymous "Nat") "mul", .str (.str .anonymous "Nat") "div",
    .str (.str .anonymous "Nat") "mod", .str (.str .anonymous "Nat") "gcd",
    .str (.str .anonymous "Nat") "pow", .str (.str .anonymous "Nat") "land",
    .str (.str .anonymous "Nat") "lor", .str (.str .anonymous "Nat") "xor",
    .str (.str .anonymous "Nat") "shiftLeft", .str (.str .anonymous "Nat") "shiftRight",
    .str (.str .anonymous "Quot") "sound"] := by decide

set_option maxRecDepth 100000 in
private theorem points_checked : (points.all fun i =>
    checkPoint ReservedNames.dependencies (addressNode i) (label i)) = true := by
  decide +kernel

/-- The three declarations mentioned by the type of `Quot.sound`. -/
private def soundNames : NameTable := [(3071, .str .anonymous "Eq"), (8721, .str .anonymous "Quot"),
  (8724, .str (.str .anonymous "Quot") "mk")]

set_option maxRecDepth 100000 in
private theorem sound_checked :
    checkPoint soundNames (addressNode quotSound) (label quotSound) = true := by
  decide +kernel

private theorem soundNames_mem : ∀ e ∈ soundNames,
    e ∈ ReservedNames.dependencies ∧ e.2 ∈ Reserved.protectedNames := by
  decide

set_option maxRecDepth 100000 in
private theorem points_closed :
    (points.all fun i => decide ((addressNode i, label i) ∈ closure)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The comparison is not trivially true: the declaration committed for
`Nat.land` does not pass as `Nat.lor`, nor `Nat.add` as `Nat.mul`. -/
theorem swapped_names :
    checkPoint ReservedNames.dependencies 8330 (.str (.str .anonymous "Nat") "lor") = false ∧
    checkPoint ReservedNames.dependencies 2398 (.str (.str .anonymous "Nat") "mul") = false := by
  decide +kernel

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {q : Point} {i : Index}

section
variable (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
include replay good

private theorem point_facts (labels : ReservedNames.Labels arena ids) (point : i ∈ points)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = label i) :
    Mentions (Listed arena ids.slot ReservedNames.dependencies) q ∧
      ∀ h : Reserved.History, Mentions (fun j => h j = some (ids.name j)) q →
        Reserved.pointMatches h q = true := by
  rw [(pinDigests_of_replay replay i.isLt).2] at binding
  exact matches_of_check replay good labels
    (name ▸ List.all_eq_true.mp points_checked i point) binding

/-- The type and the body mention only slots of the listed dependencies. -/
theorem point_mentions (labels : ReservedNames.Labels arena ids) (point : i ∈ points)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = label i) :
    Mentions (Listed arena ids.slot ReservedNames.dependencies) q :=
  (point_facts replay good labels point binding name).1

/-- **A point bound to one of the seventeen pinned addresses passes the reserved
check** in every history that recognizes the slots its type and body mention. -/
theorem point_matches (labels : ReservedNames.Labels arena ids) (point : i ∈ points)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = label i)
    (known : Mentions (fun j => canonical ds j = some (ids.name j)) q) :
    Reserved.pointMatches (canonical ds) q = true :=
  (point_facts replay good labels point binding name).2 _ known

/-- In an admitted history, only the unprotected dependencies are left to recognize. -/
theorem point_matches_of_history (labels : ReservedNames.Labels arena ids)
    (ok : Admitted ids log ds Γ) (point : i ∈ points)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = label i) (typed : Mentions (HasType Γ) q)
    (others : ∀ n c, (n, c) ∈ ReservedNames.dependencies → c ∉ Reserved.protectedNames →
      HasType Γ (ids.slot (arena n).toList) → canonical ds (ids.slot (arena n).toList) = some c) :
    Reserved.pointMatches (canonical ds) q = true := by
  refine point_matches replay good labels point binding name
    (((point_mentions replay good labels point binding name).and typed).mono ?_)
  rintro _ ⟨⟨n, c, mem, rfl⟩, present⟩
  by_cases lock : c ∈ Reserved.protectedNames
  · exact K.History.Quotient.canonical_of_typed ok present (labels n c mem ▸ lock)
  · rw [labels n c mem]
    exact others n c mem lock present

/-- **`Quot.sound` passes the reserved check in every admitted history.** -/
theorem quotSound_matches (labels : ReservedNames.Labels arena ids) (ok : Admitted ids log ds Γ)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params quotSound) q)
    (name : q.name = label quotSound) (typed : Mentions (HasType Γ) q) :
    Reserved.pointMatches (canonical ds) q = true := by
  rw [(pinDigests_of_replay replay quotSound.isLt).2] at binding
  obtain ⟨listed, passes⟩ := matches_of_check replay good (names := soundNames)
    (fun n c mem => labels n c (soundNames_mem _ mem).1) (name ▸ sound_checked) binding
  refine passes _ ((listed.and typed).mono ?_)
  rintro _ ⟨⟨n, c, mem, rfl⟩, present⟩
  obtain ⟨inside, lock⟩ := soundNames_mem _ mem
  exact K.History.Quotient.canonical_of_typed ok present (labels n c inside ▸ lock)

/-- **All seventeen points pass in every admitted history**, once the names are
known on the closure and the blocks of the closure match their records. -/
theorem point_matches_of_blocks (labels : Labels arena ids) (ok : Admitted ids log ds Γ)
    (blocks : Blocks arena ids ds) (point : i ∈ points)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = label i) (typed : Mentions (HasType Γ) q) :
    Reserved.pointMatches (canonical ds) q = true := by
  rw [(pinDigests_of_replay replay i.isLt).2] at binding
  exact closure_matches replay good labels ok blocks
    (name ▸ of_decide_eq_true (List.all_eq_true.mp points_closed i point)) binding typed

end
end VLean.EndToEnd.ReservedPoints
