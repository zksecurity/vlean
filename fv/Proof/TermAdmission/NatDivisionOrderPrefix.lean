/- Append the exact order class prefix to the arithmetic history. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatDivisionBoolPrefix
import Proof.TermAdmission.NatOrderWitness
import Proof.TermAdmission.NatLeWitness

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivOrderPrefix
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatOrderWitness (leEntries ltEntries)
open NatDivPrefix (ditePrior diteContext reachesDite)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)
private theorem natBeforeLe : NatAddWitnessCases.NatSlots diteContext := by
  let ns := NatAddWitnessCases.natSlotsBefore
  exact ⟨by have := ns.former; keepRead,by have := ns.zero; keepRead,
    by have := ns.succ; keepRead,by have := ns.recursor; keepRead⟩

abbrev lePrior : List Declaration := .family NatLeFamily.block :: ditePrior
abbrev leRoles := Reserved.roles (canonical ditePrior)
abbrev leContext := published leRoles diteContext NatLeFamily.block

theorem reachesLe : Admits lePrior leContext := by
  refine .family reachesDite ?_ ?_ (fun _ _ _ => by decide)
    (NatLeFamily.familyStep natBeforeLe.former natBeforeLe.succ (by decide) (by decide))
  · intro e mem
    rw [NatLeFamily.entries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact freshIndex reachesDite (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    rw [NatLeFamily.entries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem natAfterLe : NatAddWitnessCases.NatSlots leContext := natBeforeLe.published _ _

theorem leSlots : NatLeFamily.Slots leContext :=
  ⟨natAfterLe.former,natAfterLe.succ,
    NatLeFamily.storedF (roles := leRoles) (.head _),
    NatLeFamily.storedRefl (roles := leRoles) (.tail _ (.head _)),
    NatLeFamily.storedStep (roles := leRoles) (.tail _ (.tail _ (.head _))),
    NatLeFamily.storedRec (roles := leRoles) (.tail _ (.tail _ (.tail _ (.head _))))⟩

abbrev casesPrior := .point NatLeFamily.casesPoint :: lePrior
abbrev casesContext := publishPoint leContext NatLeFamily.casesPoint

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesLe (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatLeFamily.casesStepFor lePrior leSlots (freshIndex reachesLe (by decide))))

abbrev ltPrior := .point NatLt.ltPoint :: casesPrior
abbrev ltContext := publishPoint casesContext NatLt.ltPoint

theorem reachesLt : Admits ltPrior ltContext :=
  .point reachesCases (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatLt.step ⟨.inl leSlots.nat,.inl leSlots.succ,.inl leSlots.le⟩
      (freshIndex reachesCases (by decide)) (fun h => ((by decide : NatLt.ltPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem ltTy : ltContext.1.constType 70 0 NatLt.ltType 0 := .inr ⟨rfl,rfl,rfl⟩

abbrev leClassPrior : List Declaration := .family NatWitnessLE.block :: ltPrior
abbrev leClassContext : Context := published (Reserved.roles (canonical ltPrior)) ltContext NatWitnessLE.block
abbrev leProjPrior : List Declaration := .point NatWitnessLE.projPoint :: leClassPrior
abbrev leProjContext : Context := publishPoint leClassContext NatWitnessLE.projPoint
abbrev leInstPrior : List Declaration := .point NatWitnessLE.instPoint :: leProjPrior
abbrev leInstContext : Context := publishPoint leProjContext NatWitnessLE.instPoint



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
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessLE.projStep leClassSlots (freshIndex reachesLeClass (by decide)) (fun _ => leProjMatched)))

theorem leInstMatched : Reserved.pointMatches (canonical leProjPrior) NatWitnessLE.instPoint = true := by decide

theorem leInstSlots : NatWitnessLE.InstSlots leProjContext := by
  refine ⟨leClassSlots.point (p := NatWitnessLE.projPoint) (by decide),?_,?_⟩
  · have := natAfterLe.former
    keepRead
  · have := leSlots.le
    keepRead

theorem reachesLeInst : Admits leInstPrior leInstContext :=
  .point reachesLeProj (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessLE.instStep leInstSlots (freshIndex reachesLeProj (by decide)) (fun _ => leInstMatched)))


abbrev ltClassPrior : List Declaration := .family NatWitnessLT.block :: leInstPrior
abbrev ltClassContext : Context := published (Reserved.roles (canonical leInstPrior)) leInstContext NatWitnessLT.block
abbrev ltProjPrior : List Declaration := .point NatWitnessLT.projPoint :: ltClassPrior
abbrev ltProjContext : Context := publishPoint ltClassContext NatWitnessLT.projPoint
abbrev ltInstPrior : List Declaration := .point NatWitnessLT.instPoint :: ltProjPrior
abbrev ltInstContext : Context := publishPoint ltProjContext NatWitnessLT.instPoint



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
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessLT.projStep ltClassSlots (freshIndex reachesLtClass (by decide)) (fun _ => ltProjMatched)))

theorem ltInstMatched : Reserved.pointMatches (canonical ltProjPrior) NatWitnessLT.instPoint = true := by decide

theorem ltInstSlots : NatWitnessLT.InstSlots ltProjContext := by
  refine ⟨ltClassSlots.point (p := NatWitnessLT.projPoint) (by decide),?_,?_⟩
  · have := natAfterLe.former
    keepRead
  · have := ltTy
    keepRead

theorem reachesLtInst : Admits ltInstPrior ltInstContext :=
  .point reachesLtProj (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessLT.instStep ltInstSlots (freshIndex reachesLtProj (by decide)) (fun _ => ltInstMatched)))


end VLean.TermAdmission.NatDivOrderPrefix
