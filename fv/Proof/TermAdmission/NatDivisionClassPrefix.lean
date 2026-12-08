/- Append the authentic Add/HAdd and Sub/HSub class records and their
   instances to the division witness. The Nat instances point to the
   actual Nat.add and Nat.sub already admitted in the shared history. -/
import Proof.TermAdmission.NatDivisionDecidersPrefix
import Proof.TermAdmission.NatWitnessHAdd
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.NatWitnessOutParam

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivClassPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivDeciderPrefix (decLtPrior decLtContext reachesDecLt)
open NatWitnessOutParam (opPoint)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev opPrior := .point opPoint :: decLtPrior
abbrev opContext := publishPoint decLtContext opPoint
theorem reachesOp : Admits opPrior opContext :=
  .point reachesDecLt (freshName (by decide)) (NatWitnessOutParam.step (freshIndex reachesDecLt (by decide))
    (fun _ => by decide))

private theorem opSlots : NatWitnessOutParam.Slots opContext := NatWitnessOutParam.publishedSlots decLtContext

private theorem typeNat : opContext.1.constType 0 0 (.sort L) 0 := by
  have := NatAddWitnessCases.natSlotsBefore.former
  keepRead
private theorem typeAdd : opContext.1.constType 50 0 NatAddPoint.addType 0 := by
  have : NatDivAddPrefix.addContext.1.constType 50 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem typeSub : opContext.1.constType 39 0 NatAddPoint.addType 0 := by
  have := NatSubWitness.subDeclared
  keepRead

private abbrev addEntries : List Entry :=
  [⟨NatWitnessAdd.member.former,.former 0,1⟩,⟨NatWitnessAdd.ctor.toConstant,.ctor 0 0,1⟩,
    ⟨NatWitnessAdd.member.recursor,.recursor 0,2⟩]

abbrev addPrior := .family NatWitnessAdd.block :: opPrior
abbrev addContext := published (Reserved.roles (canonical opPrior)) opContext NatWitnessAdd.block

theorem reachesAdd : Admits addPrior addContext := by
  refine .family reachesOp ?_ ?_ (fun _ _ _ => by decide) (NatWitnessAdd.familyStep _ _)
  · intro e he
    change e ∈ addEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesOp (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    change e ∈ addEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem addSlots : NatWitnessAdd.Slots addContext := NatWitnessAdd.publishedSlots _ _

abbrev addProjPrior := .point NatWitnessAdd.projPoint :: addPrior
abbrev addProjContext := publishPoint addContext NatWitnessAdd.projPoint
abbrev addInst := NatWitnessAdd.instPoint 50
abbrev addInstPrior := .point addInst :: addProjPrior
abbrev addInstContext := publishPoint addProjContext addInst

theorem reachesAddProj : Admits addProjPrior addProjContext :=
  .point reachesAdd (freshName (by decide)) (NatWitnessAdd.projStep addSlots (freshIndex reachesAdd (by decide))
    (fun h => ((by decide : NatWitnessAdd.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesAddInst : Admits addInstPrior addInstContext := by
  have s : NatWitnessAdd.InstSlots 50 addProjContext :=
    ⟨addSlots.point (by decide),by have := typeNat; keepRead,by have := typeAdd; keepRead⟩
  exact .point reachesAddProj (freshName (by decide)) (NatWitnessAdd.instStep s (freshIndex reachesAddProj (by decide))
    (fun h => ((by decide : addInst.name ∉ Reserved.protectedNames) h).elim))

private theorem haddOp : NatWitnessOutParam.Slots addInstContext :=
  ⟨by have := opSlots.type; keepRead,by have := opSlots.value; keepRead,rfl,rfl⟩

private abbrev haddEntries : List Entry :=
  [⟨NatWitnessHAdd.member.former,.former 0,3⟩,⟨NatWitnessHAdd.ctor.toConstant,.ctor 0 0,3⟩,
    ⟨NatWitnessHAdd.member.recursor,.recursor 0,4⟩]

abbrev haddPrior := .family NatWitnessHAdd.block :: addInstPrior
abbrev haddContext := published (Reserved.roles (canonical addInstPrior)) addInstContext NatWitnessHAdd.block

theorem reachesHAdd : Admits haddPrior haddContext := by
  refine .family reachesAddInst ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHAdd.familyStep _ _ haddOp (by decide))
  · intro e he
    change e ∈ haddEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesAddInst (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    change e ∈ haddEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem haddSlots : NatWitnessHAdd.Slots haddContext := NatWitnessHAdd.publishedSlots _ _
private theorem haddOpClass : NatWitnessOutParam.Slots haddContext :=
  ⟨.inl haddOp.type,haddOp.value,rfl,rfl⟩

abbrev haddProjPrior := .point NatWitnessHAdd.projPoint :: haddPrior
abbrev haddProjContext := publishPoint haddContext NatWitnessHAdd.projPoint
abbrev haddInstPrior := .point NatWitnessHAdd.instPoint :: haddProjPrior
abbrev haddInstContext := publishPoint haddProjContext NatWitnessHAdd.instPoint

theorem reachesHAddProj : Admits haddProjPrior haddProjContext :=
  .point reachesHAdd (freshName (by decide)) (NatWitnessHAdd.projStep haddOpClass haddSlots
    (freshIndex reachesHAdd (by decide)) (fun h => ((by decide : NatWitnessHAdd.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesHAddInst : Admits haddInstPrior haddInstContext := by
  have p : addProjContext.1.constType 95 1 NatWitnessAdd.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessHAdd.InstSlots haddProjContext := ⟨haddSlots.point (by decide),haddOpClass.point (by decide),
    by have := addSlots.former; keepRead,by keepRead⟩
  exact .point reachesHAddProj (freshName (by decide)) (NatWitnessHAdd.instStep s (freshIndex reachesHAddProj (by decide))
    (fun h => ((by decide : NatWitnessHAdd.instPoint.name ∉ Reserved.protectedNames) h).elim))

private abbrev subEntries : List Entry :=
  [⟨NatWitnessSub.member.former,.former 0,1⟩,⟨NatWitnessSub.ctor.toConstant,.ctor 0 0,1⟩,
    ⟨NatWitnessSub.member.recursor,.recursor 0,2⟩]

abbrev subPrior := .family NatWitnessSub.block :: haddInstPrior
abbrev subContext := published (Reserved.roles (canonical haddInstPrior)) haddInstContext NatWitnessSub.block

theorem reachesSub : Admits subPrior subContext := by
  refine .family reachesHAddInst ?_ ?_ (fun _ _ _ => by decide) (NatWitnessSub.familyStep _ _)
  · intro e he
    change e ∈ subEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesHAddInst (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    change e ∈ subEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem subSlots : NatWitnessSub.Slots subContext := NatWitnessSub.publishedSlots _ _

abbrev subProjPrior := .point NatWitnessSub.projPoint :: subPrior
abbrev subProjContext := publishPoint subContext NatWitnessSub.projPoint
abbrev subInst := NatWitnessSub.instPoint 39
abbrev subInstPrior := .point subInst :: subProjPrior
abbrev subInstContext := publishPoint subProjContext subInst

theorem reachesSubProj : Admits subProjPrior subProjContext :=
  .point reachesSub (freshName (by decide)) (NatWitnessSub.projStep subSlots (freshIndex reachesSub (by decide))
    (fun h => ((by decide : NatWitnessSub.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesSubInst : Admits subInstPrior subInstContext := by
  have s : NatWitnessSub.InstSlots 39 subProjContext :=
    ⟨subSlots.point (by decide),by have := typeNat; keepRead,by have := typeSub; keepRead⟩
  exact .point reachesSubProj (freshName (by decide)) (NatWitnessSub.instStep s (freshIndex reachesSubProj (by decide))
    (fun h => ((by decide : subInst.name ∉ Reserved.protectedNames) h).elim))

private theorem hsubOp : NatWitnessOutParam.Slots subInstContext :=
  ⟨by have := opSlots.type; keepRead,by have := opSlots.value; keepRead,rfl,rfl⟩

private abbrev hsubEntries : List Entry :=
  [⟨NatWitnessHSub.member.former,.former 0,3⟩,⟨NatWitnessHSub.ctor.toConstant,.ctor 0 0,3⟩,
    ⟨NatWitnessHSub.member.recursor,.recursor 0,4⟩]

abbrev hsubPrior := .family NatWitnessHSub.block :: subInstPrior
abbrev hsubContext := published (Reserved.roles (canonical subInstPrior)) subInstContext NatWitnessHSub.block

theorem reachesHSub : Admits hsubPrior hsubContext := by
  refine .family reachesSubInst ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHSub.familyStep _ _ hsubOp (by decide))
  · intro e he
    change e ∈ hsubEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesSubInst (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    change e ∈ hsubEntries at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem hsubSlots : NatWitnessHSub.Slots hsubContext := NatWitnessHSub.publishedSlots _ _
private theorem hsubOpClass : NatWitnessOutParam.Slots hsubContext :=
  ⟨.inl hsubOp.type,hsubOp.value,rfl,rfl⟩

abbrev hsubProjPrior := .point NatWitnessHSub.projPoint :: hsubPrior
abbrev hsubProjContext := publishPoint hsubContext NatWitnessHSub.projPoint
abbrev hsubInstPrior := .point NatWitnessHSub.instPoint :: hsubProjPrior
abbrev hsubInstContext := publishPoint hsubProjContext NatWitnessHSub.instPoint

theorem reachesHSubProj : Admits hsubProjPrior hsubProjContext :=
  .point reachesHSub (freshName (by decide)) (NatWitnessHSub.projStep hsubOpClass hsubSlots
    (freshIndex reachesHSub (by decide)) (fun h => ((by decide : NatWitnessHSub.projPoint.name ∉ Reserved.protectedNames) h).elim))

theorem reachesHSubInst : Admits hsubInstPrior hsubInstContext := by
  have p : subProjContext.1.constType 105 1 NatWitnessSub.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessHSub.InstSlots hsubProjContext := ⟨hsubSlots.point (by decide),hsubOpClass.point (by decide),
    by have := subSlots.former; keepRead,by keepRead⟩
  exact .point reachesHSubProj (freshName (by decide)) (NatWitnessHSub.instStep s (freshIndex reachesHSubProj (by decide))
    (fun h => ((by decide : NatWitnessHSub.instPoint.name ∉ Reserved.protectedNames) h).elim))

end VLean.TermAdmission.NatDivClassPrefix
