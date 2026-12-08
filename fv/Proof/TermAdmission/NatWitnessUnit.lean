import Proof.TermAdmission.NatAddWitnessCompletion

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessUnit
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open VLean.TermAdmission.NatAddWitness

private def root : String → ConLeche.Name := .str .anonymous
private def one : Level := .succ .zero
private def unitName : ConLeche.Name := root "Unit"
private def unitCtorName : ConLeche.Name := unitName.str "unit"

/-- Source `Unit` is the transparent alias `PUnit.{1}`. -/
def unitPoint : Point :=
  ⟨22,unitName,0,.sort one,.definition (.const 4 [one])⟩

/-- Source `Unit.unit` is `PUnit.unit.{1}`, with its type read through `Unit`. -/
def unitCtorPoint : Point :=
  ⟨23,unitCtorName,0,.const 22 [],.definition (.const 5 [one])⟩

abbrev unitPrior : List Declaration := .point unitPoint :: addPrior
abbrev unitContext : Context := publishPoint addContext unitPoint
abbrev unitCtorPrior : List Declaration := .point unitCtorPoint :: unitPrior
abbrev unitCtorContext : Context := publishPoint unitContext unitCtorPoint

theorem unitAuthenticated : Reserved.pointMatches (canonical addPrior) unitPoint = true := by decide
theorem unitCtorAuthenticated : Reserved.pointMatches (canonical unitPrior) unitCtorPoint = true := by decide

private theorem unitFresh : Fresh addContext unitPoint.index :=
  freshIndex (reachesAdd goStep) (by decide)

theorem unitStep : PointStep (fun p => p.name ∈ Reserved.protectedNames →
    Reserved.pointMatches (canonical addPrior) p = true) addContext unitPoint unitContext := by
  apply PointStep.admit (u := .succ (.succ .zero)) unitFresh (fun _ => unitAuthenticated)
  · exact ⟨rfl,rfl,by decide⟩
  · exact ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩
  · intro v hit
    have eq : v = .const 4 [one] := Option.some.inj hit |>.symm
    subst v
    refine ⟨⟨rfl,rfl,by decide⟩,_,?_,.inl rfl⟩
    have former : addContext.1.constType 4 1 (.sort PUnitBlock.u0) 0 :=
      .inl (.inl (.inl (.inl (.inl (.inl (.inl NatAddWitness.belowSlots.punit))))))
    exact baseFull (.check_const 4 1 0 [one] _ _ rfl former
      (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) ⟨rfl,rfl⟩)
  · intro _ h
    cases h

theorem reachesUnit : Admits unitPrior unitContext :=
  .point (reachesAdd goStep) (freshName (by decide)) unitStep

end VLean.TermAdmission.NatWitnessUnit
