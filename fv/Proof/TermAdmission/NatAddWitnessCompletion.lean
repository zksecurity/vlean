/- Assembly of the exact source Nat.add history. The sequence publishes
each helper as a transparent definition at the index used by its readers. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatAddWitnessEvidence
import Proof.TermAdmission.NatAddWitnessRow
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddWitness
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L U)
open NatAddWitnessCases (NatSlots casesPoint matchPoint)
open NatAddGo (goPoint)
open NatAddPoint (addPoint addType helperType)

abbrev goPrior : List Declaration := .point goPoint :: matchPrior
abbrev goContext : Context := publishPoint matchContext goPoint
abbrev brecPrior : List Declaration := .point NatAddBrecOn.point :: goPrior
abbrev brecContext : Context := publishPoint goContext NatAddBrecOn.point
abbrev helperPrior : List Declaration := .point NatAddHelper.point :: brecPrior
abbrev helperContext : Context := publishPoint brecContext NatAddHelper.point
abbrev addPrior : List Declaration := .point addPoint :: helperPrior
abbrev addContext : Context := publishPoint helperContext addPoint

abbrev GoStep :=
  PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical matchPrior) p = true)
    matchContext goPoint goContext

theorem goAuthenticated : Reserved.pointMatches (canonical matchPrior) goPoint = true := by decide
theorem brecAuthenticated : Reserved.pointMatches (canonical goPrior) NatAddBrecOn.point = true := by decide
theorem helperAuthenticated : Reserved.pointMatches (canonical brecPrior) NatAddHelper.point = true := by decide
theorem addAuthenticated : Reserved.pointMatches (canonical helperPrior) addPoint = true := by decide

theorem goSlots : NatAddGo.GoSlots matchContext := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,matchBelowFacts,matchRecFacts,matchZeroFacts,matchFamilyFacts,
    ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl (.inl (.inl belowSlots.nat))
  · exact .inl (.inl (.inl belowSlots.recursor))
  · exact .inl (.inl (.inl belowSlots.punit))
  · exact .inl (.inl (.inl belowSlots.pprod))
  · exact .inl (.inl (.inl punitUnit))
  · exact .inl (.inl (.inl pprodMkType))

theorem goStep : GoStep := NatAddGo.goStep goSlots (freshIndex reachesMatch (by decide))

theorem reachesGo (step : GoStep) : Admits goPrior goContext :=
  .point reachesMatch (freshName (by decide)) step.dispatch

theorem brecSlots : NatAddBrecOn.Slots goContext := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,rfl,pprodParent,pprodFields,pprodIndData⟩
  · exact .inl (.inl (.inl (.inl belowSlots.nat)))
  · exact .inl (.inl (.inl (.inl belowSlots.recursor)))
  · exact .inl (.inl (.inl (.inl belowSlots.punit)))
  · exact .inl (.inl (.inl (.inl belowSlots.pprod)))
  · exact .inl matchBelowFacts.declared
  · exact .inr ⟨rfl,rfl,rfl⟩
  · exact .inl (.inl (.inl (.inl pprodMkType)))

theorem reachesBrec (step : GoStep) : Admits brecPrior brecContext :=
  .point (reachesGo step) (freshName (by decide))
    (NatAddBrecOn.step brecSlots (freshIndex (reachesGo step) (by decide))).dispatch

theorem helperSlots : NatAddHelper.Slots brecContext := by
  refine ⟨(matchRecFacts.nat.point goPoint).point NatAddBrecOn.point,?_,?_,?_,?_,rfl,
    pprodParent,pprodFields,pprodIndData⟩
  · exact .inl brecSlots.belowTy
  · exact .inl (.inl (NatAddWitnessCases.matchAfter casesContext))
  · exact .inl brecSlots.basis.pprod
  · exact .inl brecSlots.mkTy

theorem reachesHelper (step : GoStep) : Admits helperPrior helperContext := by
  have reads := (matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point
    (by decide) (by decide)
  have below := (matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)
  exact .point (reachesBrec step) (freshName (by decide))
    (NatAddHelper.step helperSlots (helperBelowSucc reads below)
      (freshIndex (reachesBrec step) (by decide))).dispatch

theorem reachesAdd (step : GoStep) : Admits addPrior addContext := by
  have nat := helperSlots.nat.point NatAddHelper.point
  have brecTy : helperContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inl (.inr ⟨rfl,rfl,rfl⟩)
  have helperTy : helperContext.1.constType 15 0 helperType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point (reachesHelper step) (freshName (by decide))
    (NatAddPoint.step nat brecTy helperTy addAuthenticated (freshIndex (reachesHelper step) (by decide))).dispatch

theorem addCovered : ∀ d ∈ addPrior, Covered d := by
  intro d mem
  simp only [addPrior,helperPrior,brecPrior,goPrior,matchPrior,casesPrior,belowPrior,pprodPrior,
    punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; decide
  · intro h; exact ((by decide : NatAddHelper.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddBrecOn.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : goPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : casesPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddBelow.point.name ∉ Reserved.protectedNames) h).elim
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)

theorem addModel {V : Type _} [ConLeche.SetTheory V] (step : GoStep) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate addPrior)) := by
  have ax : AxiomHypothesis V addPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [addPrior,helperPrior,brecPrior,goPrior,matchPrior,casesPrior,belowPrior,pprodPrior,
      punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V addContext ⟨addPrior,reachesAdd step⟩ addCovered ax

end VLean.TermAdmission.NatAddWitness
