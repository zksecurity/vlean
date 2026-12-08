/- The order classes over the exact Nat.le prefix: Nat.lt at 70, LE at 71 to 73, LE.le at 74,
instLENat at 75, LT at 76 to 78, LT.lt at 79 and instLTNat at 80. -/
import Proof.TermAdmission.NatWitnessLE
import Proof.TermAdmission.NatWitnessLT
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatOrderWitness
open Core Core.Admission Core.Families
open NatAddWitness
open NatLt (ltPrior ltContext reachesLt)

abbrev leClassPrior : List Declaration := .family NatWitnessLE.block :: ltPrior
abbrev leClassContext : Context := published (Reserved.roles (canonical ltPrior)) ltContext NatWitnessLE.block
abbrev leProjPrior : List Declaration := .point NatWitnessLE.projPoint :: leClassPrior
abbrev leProjContext : Context := publishPoint leClassContext NatWitnessLE.projPoint
abbrev leInstPrior : List Declaration := .point NatWitnessLE.instPoint :: leProjPrior
abbrev leInstContext : Context := publishPoint leProjContext NatWitnessLE.instPoint

theorem leEntries : NatWitnessLE.block.entries =
    [⟨NatWitnessLE.member.former,.former 0,1⟩,⟨NatWitnessLE.ctor.toConstant,.ctor 0 0,1⟩,
     ⟨NatWitnessLE.member.recursor,.recursor 0,2⟩] := rfl

theorem leClassAuthenticated : Reserved.blockMatches (canonical ltPrior) NatWitnessLE.block = true := by decide

theorem reachesLeClass : Admits leClassPrior leClassContext := by
  refine .family reachesLt ?_ ?_ (fun _ _ _ => leClassAuthenticated) (NatWitnessLE.familyStep _ _)
  · intro e mem
    rw [leEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesLt (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    rw [leEntries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide


theorem leClassSlots : NatWitnessLE.Slots leClassContext := NatWitnessLE.publishedSlots _ _

theorem leProjMatched : Reserved.pointMatches (canonical leClassPrior) NatWitnessLE.projPoint = true := by decide

theorem reachesLeProj : Admits leProjPrior leProjContext :=
  .point reachesLeClass (freshName (by decide))
    (NatWitnessLE.projStep leClassSlots (freshIndex reachesLeClass (by decide)) (fun _ => leProjMatched))

theorem leInstMatched : Reserved.pointMatches (canonical leProjPrior) NatWitnessLE.instPoint = true := by decide

theorem leInstSlots : NatWitnessLE.InstSlots leProjContext := by
  refine ⟨leClassSlots.point (p := NatWitnessLE.projPoint) (by decide),?_,?_⟩
  · iterate 4 refine Or.inl ?_
    exact NatAddWitnessCases.natSlotsBefore.former
  · iterate 3 refine Or.inl ?_
    exact NatLeWitness.leFormerAt

theorem reachesLeInst : Admits leInstPrior leInstContext :=
  .point reachesLeProj (freshName (by decide))
    (NatWitnessLE.instStep leInstSlots (freshIndex reachesLeProj (by decide)) (fun _ => leInstMatched))


abbrev ltClassPrior : List Declaration := .family NatWitnessLT.block :: leInstPrior
abbrev ltClassContext : Context := published (Reserved.roles (canonical leInstPrior)) leInstContext NatWitnessLT.block
abbrev ltProjPrior : List Declaration := .point NatWitnessLT.projPoint :: ltClassPrior
abbrev ltProjContext : Context := publishPoint ltClassContext NatWitnessLT.projPoint
abbrev ltInstPrior : List Declaration := .point NatWitnessLT.instPoint :: ltProjPrior
abbrev ltInstContext : Context := publishPoint ltProjContext NatWitnessLT.instPoint

theorem ltEntries : NatWitnessLT.block.entries =
    [⟨NatWitnessLT.member.former,.former 0,1⟩,⟨NatWitnessLT.ctor.toConstant,.ctor 0 0,1⟩,
     ⟨NatWitnessLT.member.recursor,.recursor 0,2⟩] := rfl

theorem ltClassAuthenticated : Reserved.blockMatches (canonical leInstPrior) NatWitnessLT.block = true := by decide

theorem reachesLtClass : Admits ltClassPrior ltClassContext := by
  refine .family reachesLeInst ?_ ?_ (fun _ _ _ => ltClassAuthenticated) (NatWitnessLT.familyStep _ _)
  · intro e mem
    rw [ltEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesLeInst (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    rw [ltEntries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

theorem ltClassSlots : NatWitnessLT.Slots ltClassContext := NatWitnessLT.publishedSlots _ _

theorem ltProjMatched : Reserved.pointMatches (canonical ltClassPrior) NatWitnessLT.projPoint = true := by decide

theorem reachesLtProj : Admits ltProjPrior ltProjContext :=
  .point reachesLtClass (freshName (by decide))
    (NatWitnessLT.projStep ltClassSlots (freshIndex reachesLtClass (by decide)) (fun _ => ltProjMatched))

theorem ltInstMatched : Reserved.pointMatches (canonical ltProjPrior) NatWitnessLT.instPoint = true := by decide

theorem ltInstSlots : NatWitnessLT.InstSlots ltProjContext := by
  refine ⟨ltClassSlots.point (p := NatWitnessLT.projPoint) (by decide),?_,?_⟩
  · iterate 7 refine Or.inl ?_
    exact NatAddWitnessCases.natSlotsBefore.former
  · iterate 5 refine Or.inl ?_
    exact .inr ⟨rfl,rfl,rfl⟩

theorem reachesLtInst : Admits ltInstPrior ltInstContext :=
  .point reachesLtProj (freshName (by decide))
    (NatWitnessLT.instStep ltInstSlots (freshIndex reachesLtProj (by decide)) (fun _ => ltInstMatched))


theorem orderCovered : ∀ d ∈ ltInstPrior, Covered d := by
  intro d mem
  simp only [ltInstPrior,ltProjPrior,ltClassPrior,leInstPrior,leProjPrior,leClassPrior,ltPrior,NatLeWitness.lePrior,
    natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro h; exact ((by decide : NatWitnessLT.instPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessLT.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [ltEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro h; exact ((by decide : NatWitnessLE.instPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessLE.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [leEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro h; exact ((by decide : NatLt.ltPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [NatLeFamily.entries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)

theorem orderModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate ltInstPrior)) := by
  have ax : AxiomHypothesis V ltInstPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [ltInstPrior,ltProjPrior,ltClassPrior,leInstPrior,leProjPrior,leClassPrior,ltPrior,NatLeWitness.lePrior,
      natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq <;> cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V ltInstContext ⟨ltInstPrior,reachesLtInst⟩ orderCovered ax

/-- The order classes with their Nat instances over the exact Nat.le prefix, with a model. -/
theorem reservedOrderWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      canonical h.declarations 70 = some NatLt.ltName ∧
      canonical h.declarations 71 = some NatWitnessLE.key ∧
      canonical h.declarations 74 = some NatWitnessLE.projName ∧
      canonical h.declarations 75 = some NatWitnessLE.instName ∧
      canonical h.declarations 76 = some NatWitnessLT.key ∧
      canonical h.declarations 79 = some NatWitnessLT.projName ∧
      canonical h.declarations 80 = some NatWitnessLT.instName ∧
      Γ.1.constType 75 0 NatWitnessLE.instType 0 ∧ Γ.1.constType 80 0 NatWitnessLT.instType 0 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨ltInstPrior,reachesLtInst⟩,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    .inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))),.inr ⟨rfl,rfl,rfl⟩,orderCovered,orderModel⟩

end VLean.TermAdmission.NatOrderWitness
