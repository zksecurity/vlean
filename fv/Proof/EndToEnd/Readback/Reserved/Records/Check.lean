import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Records
import Proof.EndToEnd.Readback.Reserved.Assignment
import Proof.EndToEnd.Readback.Wrappers.SetupModel
import Proof.K.Slot.CtorPositions

/-! The premises of `described_of_setup` hold together, and controls show
that the description and its table reject changed data. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Core.Admission
open K.History (Assignment)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

theorem described_premises :
    ∃ (arena : Nat → Vector F 8) (params : Array F) (log : J0.Log) (ids : Assignment),
      K.ExportCore.SetupReplay arena params log ∧ ¬J0.Bad log ∧ J0.Functional log ∧ Labels arena ids ∧
      ∀ n ∈ reservedRoots, described log ids (arena n).toList := by
  obtain ⟨params, log, setup⟩ := Pins.setup_exists
  obtain ⟨arena, replay⟩ := setup.replay
  obtain ⟨ids, _, _, _, _, labels, _⟩ := assignment_of_setup ⟨⟨[], [], 0, 0, 0, []⟩, 0, 0⟩ setup replay
  exact ⟨arena, params, log, ids, replay, setup.good, setup.functional, labels.basic,
    fun _ root => described_of_setup replay setup.good labels.basic root⟩

/-- No description of the block of `Bool` lists `Bool.true` first. -/
theorem bool_order {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
    (replay : K.ExportCore.SetupReplay arena params log) (functional : J0.Functional log)
    (labels : Labels arena ids) {id : Reserved.FamilyIdentity} {former : J0.Digest} {type : ConLeche.Expr}
    (swapped : id.constructors[0]? = some (ConLeche.boolTrueName, type)) :
    ¬Description log ids (arena 668).toList id former := by
  intro described
  obtain ⟨a, opened, _, spec⟩ := described.constructors 0 _ swapped
  have row : Row familyTable 670 #address![54, 1, 0, 0] [668] := ⟨_, rfl, rfl⟩
  cases K.Slot.CtorPositions.absorb_functional functional opened
    (row.absorb replay (.of_check replay familyTable_checked))
  have name : ConLeche.boolFalseName = ConLeche.boolTrueName := (labels 670 ConLeche.boolFalseName (by decide)).symm.trans
    spec.name
  exact absurd name (by decide)

/-- A type with a relative reference to another member does not decode. -/
example : refAt id 614 [(1, [52])] 1 = none ∧ refAt id 614 [(1, [45, 2])] 1 = none := by
  constructor <;> rfl

set_option maxRecDepth 10000 in
/-- The interface root of `Bool` does not list its constructors in the other order. -/
example : Pins.checkTable [(667, [40, 636, 644, 640, 666])] = false := by
  rw [Pins.checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

end VLean.EndToEnd.ReservedNames

#print axioms VLean.EndToEnd.ReservedNames.described_of_setup
#print axioms VLean.EndToEnd.ReservedNames.described_premises
#print axioms VLean.EndToEnd.ReservedNames.bool_order
