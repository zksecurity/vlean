/- Extend the combined division and modulus prefix with their exported
   class instances. The indices of the instances are shared by all
   subsequent well-founded arithmetic witness histories. -/
import Proof.TermAdmission.NatModuloRealHistory
import Proof.TermAdmission.NatWitnessHMod
import Proof.TermAdmission.NatWitnessHDiv

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatModuloRealClasses
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatModuloRealHistory (modPrior modContext reachesMod)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev modClassPrior := .family NatWitnessMod.block :: modPrior
abbrev modClassContext := published (Reserved.roles (canonical modPrior)) modContext NatWitnessMod.block
abbrev projPrior := .point NatWitnessMod.projPoint :: modClassPrior
abbrev projContext := publishPoint modClassContext NatWitnessMod.projPoint
abbrev instMod := NatWitnessMod.instPoint 138
abbrev instModPrior := .point instMod :: projPrior
abbrev instModContext := publishPoint projContext instMod
abbrev hmodPrior := .family NatWitnessHMod.block :: instModPrior
abbrev hmodContext := published (Reserved.roles (canonical instModPrior)) instModContext NatWitnessHMod.block
abbrev hprojPrior := .point NatWitnessHMod.projPoint :: hmodPrior
abbrev hprojContext := publishPoint hmodContext NatWitnessHMod.projPoint
abbrev hinstPrior := .point NatWitnessHMod.instPoint :: hprojPrior
abbrev hinstContext := publishPoint hprojContext NatWitnessHMod.instPoint
private def divEntries : List Entry :=
  let m := NatWitnessMod.member
  [⟨m.former,.former 0,1⟩,⟨NatWitnessMod.ctor.toConstant,.ctor 0 0,1⟩,⟨m.recursor,.recursor 0,2⟩]
private def hmodEntries : List Entry :=
  let m := NatWitnessHMod.member
  [⟨m.former,.former 0,3⟩,⟨NatWitnessHMod.ctor.toConstant,.ctor 0 0,3⟩,⟨m.recursor,.recursor 0,4⟩]

theorem reachesClass : Admits modClassPrior modClassContext := by
  have r := reachesMod
  refine .family r ?_ ?_ (fun _ _ _ => by decide) (NatWitnessMod.familyStep _ _)
  · intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem cls : NatWitnessMod.Slots modClassContext := NatWitnessMod.publishedSlots _ _

theorem reachesProj : Admits projPrior projContext :=
  let r := reachesClass
  .point r (freshName (by decide))
    (NatWitnessMod.projStep cls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessMod.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesInst : Admits instModPrior instModContext := by
  have r := reachesProj
  have n := NatAddWitnessCases.natSlotsBefore.former
  have d : modContext.1.constType 138 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide))
    (NatWitnessMod.instStep ⟨cls.point (by decide),by keepRead,by keepRead⟩ (freshIndex r (by decide))
      (fun h => ((by decide : instMod.name ∉ Reserved.protectedNames) h).elim))

private theorem opBefore : NatWitnessOutParam.Slots instModContext := by
  let s := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.idxContext
  exact ⟨by have := s.type; keepRead,by have := s.value; keepRead,rfl,rfl⟩

theorem reachesHMod : Admits hmodPrior hmodContext := by
  have r := reachesInst
  refine .family r ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHMod.familyStep _ _ opBefore (by decide))
  · intro e mem
    change e ∈ hmodEntries at mem
    simp only [hmodEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ hmodEntries at mem
    simp only [hmodEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem hcls : NatWitnessHMod.Slots hmodContext := NatWitnessHMod.publishedSlots _ _
private theorem opAt : NatWitnessOutParam.Slots hmodContext := ⟨.inl opBefore.type,opBefore.value,rfl,rfl⟩

theorem reachesHProj : Admits hprojPrior hprojContext :=
  let r := reachesHMod
  .point r (freshName (by decide))
    (NatWitnessHMod.projStep opAt hcls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHMod.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesHInst : Admits hinstPrior hinstContext := by
  have r := reachesHProj
  have a := cls.former
  have b : projContext.1.constType 303 1 NatWitnessMod.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide))
    (NatWitnessHMod.instStep ⟨hcls.point (by decide),opAt.point (by decide),by keepRead,by keepRead⟩
      (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHMod.instPoint.name ∉ Reserved.protectedNames) h).elim))

private abbrev ModEndPrior := hinstPrior
private abbrev ModEndContext := hinstContext
private theorem reachesModClasses : Admits ModEndPrior ModEndContext := reachesHInst

namespace Div

abbrev divClassPrior := .family NatWitnessDiv.block :: ModEndPrior
abbrev divClassContext := published (Reserved.roles (canonical ModEndPrior)) ModEndContext NatWitnessDiv.block
abbrev projPrior := .point NatWitnessDiv.projPoint :: divClassPrior
abbrev projContext := publishPoint divClassContext NatWitnessDiv.projPoint
abbrev instDiv := NatWitnessDiv.instPoint 187
abbrev instDivPrior := .point instDiv :: projPrior
abbrev instDivContext := publishPoint projContext instDiv
abbrev hhinstPrior := .family NatWitnessHDiv.block :: instDivPrior
abbrev hhinstContext := published (Reserved.roles (canonical instDivPrior)) instDivContext NatWitnessHDiv.block
abbrev hprojPrior := .point NatWitnessHDiv.projPoint :: hhinstPrior
abbrev hprojContext := publishPoint hhinstContext NatWitnessHDiv.projPoint
abbrev hinstPrior := .point NatWitnessHDiv.instPoint :: hprojPrior
abbrev hinstContext := publishPoint hprojContext NatWitnessHDiv.instPoint
private def divEntries : List Entry :=
  let m := NatWitnessDiv.member
  [⟨m.former,.former 0,1⟩,⟨NatWitnessDiv.ctor.toConstant,.ctor 0 0,1⟩,⟨m.recursor,.recursor 0,2⟩]
private def hdivEntries : List Entry :=
  let m := NatWitnessHDiv.member
  [⟨m.former,.former 0,3⟩,⟨NatWitnessHDiv.ctor.toConstant,.ctor 0 0,3⟩,⟨m.recursor,.recursor 0,4⟩]

theorem reachesClass : Admits divClassPrior divClassContext := by
  have r := reachesModClasses
  refine .family r ?_ ?_ (fun _ _ _ => by decide) (NatWitnessDiv.familyStep _ _)
  · intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem cls : NatWitnessDiv.Slots divClassContext := NatWitnessDiv.publishedSlots _ _

theorem reachesProj : Admits projPrior projContext :=
  let r := reachesClass
  .point r (freshName (by decide))
    (NatWitnessDiv.projStep cls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessDiv.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesInst : Admits instDivPrior instDivContext := by
  have r := reachesProj
  have n := NatAddWitnessCases.natSlotsBefore.former
  have h : NatDivisionRealHistory.divContext.1.constType 187 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have d : ModEndContext.1.constType 187 0 NatAddPoint.addType 0 := by keepRead
  exact .point r (freshName (by decide))
    (NatWitnessDiv.instStep ⟨cls.point (by decide),by keepRead,by keepRead⟩ (freshIndex r (by decide))
      (fun h => ((by decide : instDiv.name ∉ Reserved.protectedNames) h).elim))

private theorem opBefore : NatWitnessOutParam.Slots instDivContext := by
  let s := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.idxContext
  exact ⟨by have := s.type; keepRead,by have := s.value; keepRead,rfl,rfl⟩

theorem reachesHDiv : Admits hhinstPrior hhinstContext := by
  have r := reachesInst
  refine .family r ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHDiv.familyStep _ _ opBefore (by decide))
  · intro e mem
    change e ∈ hdivEntries at mem
    simp only [hdivEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ hdivEntries at mem
    simp only [hdivEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem hcls : NatWitnessHDiv.Slots hhinstContext := NatWitnessHDiv.publishedSlots _ _
private theorem opAt : NatWitnessOutParam.Slots hhinstContext := ⟨.inl opBefore.type,opBefore.value,rfl,rfl⟩

theorem reachesHProj : Admits hprojPrior hprojContext :=
  let r := reachesHDiv
  .point r (freshName (by decide))
    (NatWitnessHDiv.projStep opAt hcls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHDiv.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesHInst : Admits hinstPrior hinstContext := by
  have r := reachesHProj
  have a := cls.former
  have b : projContext.1.constType 143 1 NatWitnessDiv.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide))
    (NatWitnessHDiv.instStep ⟨hcls.point (by decide),opAt.point (by decide),by keepRead,by keepRead⟩
      (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHDiv.instPoint.name ∉ Reserved.protectedNames) h).elim))

end Div

theorem authenticated :
    canonical Div.hinstPrior 138 = some ConLeche.natModName ∧
    canonical Div.hinstPrior 187 = some ConLeche.natDivName ∧
    canonical Div.hinstPrior 304 = some (ConLeche.natName.str "instMod") ∧
    canonical Div.hinstPrior 144 = some (ConLeche.natName.str "instDiv") ∧
    canonical Div.hinstPrior 309 = some (.str .anonymous "instHMod") ∧
    canonical Div.hinstPrior 149 = some (.str .anonymous "instHDiv") := by decide

end VLean.TermAdmission.NatModuloRealClasses
