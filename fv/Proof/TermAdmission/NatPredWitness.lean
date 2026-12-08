/- Assembly of an admitted history containing the exported OfNat numeral helpers, Unit, Unit.unit,
Nat.pow.match_1 at slot 36 and the protected Nat.pred at slot 37. It extends the exact
Nat.brecOn history with Unit and Unit.unit at 22 and 23, OfNat at 28 to 30 and its numeral
helpers at 31 and 32. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.NatBeqWitnessUnit
import Proof.TermAdmission.NatWitnessOfNat
import Proof.TermAdmission.NatPredWitnessPoint
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatPredWitness
open Core Core.Admission Core.Families
open NatAddWitness
open NatBleWitness (freshFamilyNames)
open NatBeqUnit (unitPoint unitCtorPoint)
open NatWitnessOfNat (projPoint instPoint)
open NatAddGo (goPoint)

abbrev unitPrior : List Declaration := .point unitPoint :: brecPrior
abbrev unitContext : Context := publishPoint brecContext unitPoint
abbrev unitCtorPrior : List Declaration := .point unitCtorPoint :: unitPrior
abbrev unitCtorContext : Context := publishPoint unitContext unitCtorPoint
abbrev ofNatPrior : List Declaration := .family NatWitnessOfNat.block :: unitCtorPrior
abbrev ofNatContext : Context :=
  published (Reserved.roles (canonical unitCtorPrior)) unitCtorContext NatWitnessOfNat.block
abbrev projPrior : List Declaration := .point projPoint :: ofNatPrior
abbrev projContext : Context := publishPoint ofNatContext projPoint
abbrev instPrior : List Declaration := .point instPoint :: projPrior
abbrev instContext : Context := publishPoint projContext instPoint
abbrev matchPrior' : List Declaration := .point NatPredMatch.matchPoint :: instPrior
abbrev matchContext' : Context := publishPoint instContext NatPredMatch.matchPoint
abbrev predPrior : List Declaration := .point NatPredPoint.predPoint :: matchPrior'
abbrev predContext : Context := publishPoint matchContext' NatPredPoint.predPoint

theorem unitAuthenticated : Reserved.pointMatches (canonical brecPrior) unitPoint = true := by decide
theorem unitCtorAuthenticated : Reserved.pointMatches (canonical unitPrior) unitCtorPoint = true := by decide

theorem natBrec : NatAddWitnessCases.NatSlots brecContext :=
  (matchRecFacts.nat.point goPoint).point NatAddBrecOn.point

theorem reachesUnit : Admits unitPrior unitContext :=
  .point (reachesBrec goStep) (freshName (by decide))
    (NatBeqUnit.unitStep (.inl brecSlots.basis.punit)
      (freshIndex (reachesBrec goStep) (by decide)) (fun _ => unitAuthenticated))

theorem reachesUnitCtor : Admits unitCtorPrior unitCtorContext :=
  .point reachesUnit (freshName (by decide))
    (NatBeqUnit.unitCtorStep (.inl (.inl (.inl (.inl (.inl punitUnit)))))
      (freshIndex reachesUnit (by decide)) (fun _ => unitCtorAuthenticated))

theorem natUnit : NatAddWitnessCases.NatSlots unitCtorContext :=
  (natBrec.point unitPoint).point unitCtorPoint

theorem ofNatEntries : NatWitnessOfNat.block.entries =
    [⟨NatWitnessOfNat.member.former,.former 0,1⟩,⟨NatWitnessOfNat.ctor.toConstant,.ctor 0 0,1⟩,
     ⟨NatWitnessOfNat.member.recursor,.recursor 0,2⟩] := rfl

theorem reachesOfNat : Admits ofNatPrior ofNatContext := by
  apply NatWitnessOfNat.reached reachesUnitCtor natUnit (by decide)
  · intro e mem
    rw [ofNatEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesUnitCtor (by decide)
  · apply freshFamilyNames
    intro e he
    rw [ofNatEntries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide


theorem ofNatSlots : NatWitnessOfNat.Slots ofNatContext := NatWitnessOfNat.publishedSlots _ natUnit

theorem projMatched : Reserved.pointMatches (canonical ofNatPrior) projPoint = true := by decide
theorem instMatched : Reserved.pointMatches (canonical projPrior) instPoint = true := by decide

theorem reachesProj : Admits projPrior projContext :=
  .point reachesOfNat (freshName (by decide))
    (NatWitnessOfNat.projStep ofNatSlots (freshIndex reachesOfNat (by decide))
      (fun h => ((by decide : projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesInst : Admits instPrior instContext :=
  .point reachesProj (freshName (by decide))
    (NatWitnessOfNat.instStep (ofNatSlots.point (p := projPoint) (by decide)) (freshIndex reachesProj (by decide))
      (fun h => ((by decide : instPoint.name ∉ Reserved.protectedNames) h).elim))

theorem numeralSlots : NatWitnessOfNat.NumeralSlots instContext :=
  ⟨(ofNatSlots.point (p := projPoint) (by decide)).point (p := instPoint) (by decide),
    .inl (.inr ⟨rfl,rfl,rfl⟩),.inr ⟨rfl,rfl,rfl⟩,.inl (.inr ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem casesAt : instContext.1.constType 11 1 NatAddWitnessCases.casesType 0 := by
  iterate 5 refine Or.inl ?_
  exact .inl (.inl (.inl (NatAddWitnessCases.casesAfter belowContext)))

theorem matchSlots : NatPredMatch.Slots instContext := by
  refine ⟨(ofNatSlots.nat.point projPoint).point instPoint,?_,numeralSlots,casesAt,?_,?_,?_,?_⟩
  · exact ⟨.inl (.inl (.inl (NatBeqUnit.unitSlots brecContext).ty)),
      .inl (.inl (.inl (NatBeqUnit.unitSlots brecContext).unit))⟩
  all_goals decide


theorem reachesMatch : Admits matchPrior' matchContext' :=
  .point reachesInst (freshName (by decide))
    (NatPredMatch.matchStepFor instPrior matchSlots (freshIndex reachesInst (by decide))).dispatch

theorem predAuthenticated :
    Reserved.pointMatches (canonical matchPrior') NatPredPoint.predPoint = true := by decide

theorem predSlots : NatPredPoint.PredSlots matchContext' := by
  refine ⟨⟨matchSlots.nat.point NatPredMatch.matchPoint,
    ⟨.inl matchSlots.units.ty,.inl matchSlots.units.unit⟩,?_,.inl casesAt,?_,?_,?_,?_⟩,
    NatPredMatch.matchAfter instContext⟩
  · exact ⟨matchSlots.numerals.basis.point (p := NatPredMatch.matchPoint) (by decide),
      .inl numeralSlots.projTypeAt,.inl numeralSlots.instTypeAt,.inl numeralSlots.projValueAt,
      .inl numeralSlots.instValueAt,rfl,rfl,rfl,rfl⟩
  all_goals decide

theorem reachesPred : Admits predPrior predContext :=
  .point reachesMatch (freshName (by decide))
    (NatPredPoint.step predSlots predAuthenticated (freshIndex reachesMatch (by decide))).dispatch

theorem predDeclared : predContext.1.constType 37 0 NatPredPoint.predType 0 := .inr ⟨rfl,rfl,rfl⟩
theorem matchDeclared : predContext.1.constType 36 1 NatPredMatch.matchType 0 :=
  .inl (NatPredMatch.matchAfter instContext)

theorem predCovered : ∀ d ∈ predPrior, Covered d := by
  intro d mem
  simp only [predPrior,matchPrior',instPrior,projPrior,ofNatPrior,unitCtorPrior,unitPrior,brecPrior,goPrior,
    matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (intro h; exact ((by decide : _ ∉ Reserved.protectedNames) h).elim)
    | (intro _; decide)
    | exact .inl (by decide)
    | exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)
    | skip


theorem predModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate predPrior)) := by
  have ax : AxiomHypothesis V predPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [predPrior,matchPrior',instPrior,projPrior,ofNatPrior,unitCtorPrior,unitPrior,brecPrior,goPrior,
      matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,
      or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V predContext ⟨predPrior,reachesPred⟩ predCovered ax

/-- An admitted source history containing the protected Nat.pred and the exported
Nat.pow.match_1 it calls, with a model of its constants. -/
theorem reservedNatPredWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      Declaration.point NatPredPoint.predPoint ∈ h.declarations ∧
      Declaration.point NatPredMatch.matchPoint ∈ h.declarations ∧
      canonical h.declarations 37 = some ConLeche.natPredName ∧
      canonical h.declarations 36 = some NatPredMatch.matchName ∧
      Γ.1.constType 37 0 NatPredPoint.predType 0 ∧ Γ.1.constType 36 1 NatPredMatch.matchType 0 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨predPrior,reachesPred⟩,.head _,.tail _ (.head _),by decide,by decide,
    predDeclared,matchDeclared,predCovered,predModel⟩

end VLean.TermAdmission.NatPredWitness
