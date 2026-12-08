import Proof.TermAdmission.NatAddWitnessCompletion

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessUnit
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open CoreSoundness.IotaWitness (spine)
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

private theorem unitCtorFresh : Fresh unitContext unitCtorPoint.index :=
  freshIndex reachesUnit (by decide)

private theorem unitCtorValueRed :
    Core.Red unitContext.1 unitContext.2 (.const 22 []) (.const 4 [one]) := by
  exact baseFull (Core.Recursive.BaseRow.red_delta 22 0 0 [] (.const 4 [one])
    (.sort one) (.const 4 [one]) rfl (by decide) (by decide)
    (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl,rfl⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem unitCtorValueConversion :
    Converts unitContext (.const 4 [one]) (.const 22 []) := by
  have reductionShape : Shape unitContext.1 (.const 4 [one]) :=
    NatAddGo.shapeConst (spine 4 [one] []) (by decide) (by decide)
  have forward : Core.DefEq unitContext.1 unitContext.2 (.const 22 []) (.const 4 [one]) false :=
    baseFull (.defeq_red _ _ _ false false false unitCtorValueRed (fun h => nomatch h)
      (fun _ => rfl) (fun _ => reductionShape) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_symm _ _ false false forward ⟨rfl,rfl,.inl rfl⟩))

theorem unitCtorStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical unitPrior) p = true)
    unitContext unitCtorPoint unitCtorContext := by
  apply PointStep.admit (u := .succ .zero) unitCtorFresh (fun _ => unitCtorAuthenticated)
  · exact ⟨rfl,rfl,by decide⟩
  · have aliasType : unitContext.1.constType 22 0 (.sort one) 0 := .inr ⟨rfl,rfl,rfl⟩
    exact ⟨.sort one,baseFull (.check_const 22 0 0 [] _ _ rfl aliasType
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩),.inl rfl⟩
  · intro v hit
    have eq : v = .const 5 [one] := Option.some.inj hit |>.symm
    subst v
    refine ⟨⟨rfl,rfl,by decide⟩,⟨.const 4 [one],?_,unitCtorValueConversion⟩⟩
    have ctorType : unitContext.1.constType 5 1 (.const 4 [PUnitBlock.u0]) 0 :=
      .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl NatAddWitness.punitUnit)))))))
    exact baseFull (.check_const 5 1 0 [one] _ _ rfl ctorType
      (.linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _)
        (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))) ⟨rfl,rfl⟩)
  · intro proof h
    simp [unitCtorPoint] at h

theorem reachesUnitCtor : Admits unitCtorPrior unitCtorContext :=
  .point reachesUnit (freshName (by decide)) unitCtorStep

end VLean.TermAdmission.NatWitnessUnit
