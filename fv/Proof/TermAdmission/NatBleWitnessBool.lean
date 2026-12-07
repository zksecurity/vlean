/- The Bool family at slots 15 to 18, placed after the exact Nat.brecOn history.
Its reserved roles supply the Bool constructor addresses the literal rows read. -/
import Proof.TermAdmission.NatAddWitnessCompletion
import Proof.TermAdmission.BoolWitnessSlots

set_option autoImplicit false
namespace VLean.TermAdmission.NatBleWitness
open Core Core.Admission Core.Families
open NatAddWitness

abbrev boolBlock : Block := BoolWitness.exampleBlock true
abbrev boolPrior : List Declaration := .family boolBlock :: brecPrior
abbrev boolContext : Context := published (Reserved.roles (canonical brecPrior)) brecContext boolBlock

theorem freshFamilyNames {prior : List Declaration} {b : Block}
    (unused : ∀ e ∈ b.entries, e.constant.name ∉ (historyEntries prior).map Prod.snd) :
    NewNames prior (.family b) := by
  intro c hc prev hp old ho equal
  obtain ⟨e,he,rfl⟩ : ∃ e ∈ b.entries, (e.constant.index,e.constant.name) = c := by
    simpa [Declaration.constants] using hc
  apply unused e he
  have source : old ∈ historyEntries prior := List.mem_flatMap.mpr ⟨prev,hp,ho⟩
  have hit := List.mem_map_of_mem (f := Prod.snd) source
  change e.constant.name = old.2 at equal
  exact equal ▸ hit

theorem boolBlockEntries : boolBlock.entries =
    [⟨(BoolWitness.exampleMember true).former,.former 0,0⟩,
     ⟨(BoolWitness.exampleLeft true).toConstant,.ctor 0 0,0⟩,
     ⟨(BoolWitness.exampleRight true).toConstant,.ctor 0 1,0⟩,
     ⟨(BoolWitness.exampleMember true).recursor,.recursor 0,1⟩] := rfl

theorem boolFresh (step : GoStep) : ∀ e ∈ boolBlock.entries, Fresh brecContext e.constant.index := by
  intro e he
  rw [boolBlockEntries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact freshIndex (reachesBrec step) (by decide)

theorem boolNew : NewNames brecPrior (.family boolBlock) := by
  apply freshFamilyNames
  intro e he
  rw [boolBlockEntries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem boolAuthenticated : Reserved.blockMatches (canonical brecPrior) boolBlock = true := by decide

theorem reachesBool (step : GoStep) : Admits boolPrior boolContext :=
  .family (reachesBrec step) (boolFresh step) boolNew (fun _ _ _ => boolAuthenticated)
    (BoolWitness.exampleDirectAdmission true _ _ _)

end VLean.TermAdmission.NatBleWitness
