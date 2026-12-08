/- Exact bounded integers at the base of the pinned Char definitions. -/
import Proof.TermAdmission.StringWitnessNatPrefix
import Proof.TermAdmission.StringWitnessListSlots
import Proof.TermAdmission.NatWitnessBitVecOps

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessFinPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open StringWitnessNatPrefix (powPrior powContext reachesPow)
open scoped StringWitnessNatPrefix
open NatDivisionWitness (numeralTyped)

theorem freshFamily {G : Context} {prior : List Declaration} (reached : Admits prior G)
    {b : Block} (ok : b.entries.all
      (fun e => !(historyEntries prior |>.map Prod.fst).contains e.constant.index) = true) :
    ∀ e ∈ b.entries, Fresh G e.constant.index := by
  intro e mem
  apply freshIndex reached
  intro hit
  have off := List.all_eq_true.mp ok e mem
  rw [List.contains_iff_mem.mpr hit] at off
  contradiction

theorem newFamily {prior : List Declaration} {b : Block} (ok :
    (Declaration.family b).constants.all
      (fun p => !(historyEntries prior |>.map Prod.snd).contains p.2) = true) :
    NewNames prior (.family b) := by
  intro x hx d hd y hy equal
  have a : y ∈ historyEntries prior := List.mem_flatMap.mpr ⟨d,hd,hy⟩
  have yes := List.mem_map_of_mem (f := Prod.snd) a
  have off := List.all_eq_true.mp ok x hx
  rw [equal,List.contains_iff_mem.mpr yes] at off
  contradiction

scoped macro "witnessFamily" r:ident step:term : tactic => `(tactic|
  exact .family $r (freshFamily $r (by decide)) (newFamily (by decide)) (fun _ _ _ => by decide) $step)
scoped macro "witnessPoint" r:ident step:term : tactic => `(tactic|
  exact .point $r (freshName (by decide)) ($step (freshIndex $r (by decide)) (fun _ => by decide)))

scoped macro "readWitnessOut" : tactic => `(tactic|
  (let a := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
   exact ⟨by have := a.type; keepWitnessRead,by have := a.value; keepWitnessRead,rfl,rfl⟩))

private theorem natAfterPow : powContext.1.constType 0 0 (.sort L) 0 :=
  (show NatAddWitnessCases.NatSlots powContext from by readWitnessNat).former
private theorem ltp : NatDivOrderPrefix.ltProjContext.1.constType 79 1 NatWitnessLT.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem lti : NatDivOrderPrefix.ltInstContext.1.constType 80 0 NatWitnessLT.instType 0 := .inr ⟨rfl,rfl,rfl⟩

scoped macro "readWitnessFinNeeds" : tactic => `(tactic|
  exact ⟨by have := natAfterPow; keepWitnessRead,by have := ltp; keepWitnessRead,by have := lti; keepWitnessRead⟩)

abbrev natPowPrior := .family NatWitnessNatPow.block :: powPrior
abbrev natPowContext := published (Reserved.roles (canonical powPrior)) powContext NatWitnessNatPow.block
abbrev natPowProj := NatWitnessNatPow.projPoint 323
abbrev natPowProjPrior := .point natPowProj :: natPowPrior
abbrev natPowProjContext := publishPoint natPowContext natPowProj
abbrev natPowInst := NatWitnessNatPow.instPoint 44
abbrev natPowInstPrior := .point natPowInst :: natPowProjPrior
abbrev natPowInstContext := publishPoint natPowProjContext natPowInst
abbrev powClassPrior := .family NatWitnessPow.block :: natPowInstPrior
abbrev powClassContext := published (Reserved.roles (canonical natPowInstPrior)) natPowInstContext NatWitnessPow.block
abbrev powProj := NatWitnessPow.projPoint 324
abbrev powProjPrior := .point powProj :: powClassPrior
abbrev powProjContext := publishPoint powClassContext powProj
abbrev powInst := NatWitnessPow.instPoint 323
abbrev powInstPrior := .point powInst :: powProjPrior
abbrev powInstContext := publishPoint powProjContext powInst
abbrev hPowPrior := .family NatWitnessHPow.block :: powInstPrior
abbrev hPowContext := published (Reserved.roles (canonical powInstPrior)) powInstContext NatWitnessHPow.block
abbrev hPowProjPrior := .point NatWitnessHPow.projPoint :: hPowPrior
abbrev hPowProjContext := publishPoint hPowContext NatWitnessHPow.projPoint
abbrev hPowInst := NatWitnessHPow.instPoint 324
abbrev hPowInstPrior := .point hPowInst :: hPowProjPrior
abbrev hPowInstContext := publishPoint hPowProjContext hPowInst

theorem reachesNatPow : Admits natPowPrior natPowContext := by
  witnessFamily reachesPow (NatWitnessNatPow.familyStep _ _ natAfterPow)
private theorem npSlots : NatWitnessNatPow.Slots natPowContext :=
  NatWitnessNatPow.publishedSlots _ _ natAfterPow
theorem reachesNatPowProj : Admits natPowProjPrior natPowProjContext := by
  witnessPoint reachesNatPow (NatWitnessNatPow.projStep npSlots)
theorem reachesNatPowInst : Admits natPowInstPrior natPowInstContext := by
  have p : powContext.1.constType 44 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessNatPow.InstSlots 44 natPowProjContext := ⟨npSlots.point (by decide),by keepWitnessRead⟩
  witnessPoint reachesNatPowProj (NatWitnessNatPow.instStep s)

theorem reachesPowClass : Admits powClassPrior powClassContext := by
  witnessFamily reachesNatPowInst (NatWitnessPow.familyStep _ _)
private theorem pSlots : NatWitnessPow.Slots powClassContext := NatWitnessPow.publishedSlots _ _
theorem reachesPowProj : Admits powProjPrior powProjContext := by
  witnessPoint reachesPowClass (NatWitnessPow.projStep pSlots)
theorem reachesPowInst : Admits powInstPrior powInstContext := by
  have f := npSlots.former
  have p : natPowProjContext.1.constType 323 1 NatWitnessNatPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessPow.InstSlots 323 powProjContext :=
    ⟨pSlots.point (by decide),by have := natAfterPow; keepWitnessRead,by keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesPowProj (NatWitnessPow.instStep s)

theorem reachesHPow : Admits hPowPrior hPowContext := by
  witnessFamily reachesPowInst (NatWitnessHPow.familyStep _ _ (by readWitnessOut) (by decide))
private theorem hpSlots : NatWitnessHPow.Slots hPowContext := NatWitnessHPow.publishedSlots _ _
theorem reachesHPowProj : Admits hPowProjPrior hPowProjContext := by
  witnessPoint reachesHPow (NatWitnessHPow.projStep (by readWitnessOut) hpSlots)
theorem reachesHPowInst : Admits hPowInstPrior hPowInstContext := by
  have f := pSlots.former
  have p : powProjContext.1.constType 324 2 NatWitnessPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessHPow.InstSlots 324 hPowProjContext :=
    ⟨hpSlots.point (by decide),by readWitnessOut,by keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesHPowProj (NatWitnessHPow.instStep s)

abbrev finPrior := .family NatWitnessFin.block :: hPowInstPrior
abbrev finContext := published (Reserved.roles (canonical hPowInstPrior)) hPowInstContext NatWitnessFin.block
abbrev finValPrior := .point NatWitnessFin.projPoint :: finPrior
abbrev finValContext := publishPoint finContext NatWitnessFin.projPoint
abbrev bitVecPrior := .family NatWitnessBitVec.block :: finValPrior
abbrev bitVecContext := published (Reserved.roles (canonical finValPrior)) finValContext NatWitnessBitVec.block

theorem reachesFin : Admits finPrior finContext := by
  witnessFamily reachesHPowInst (NatWitnessFin.familyStep _ _ (by readWitnessFinNeeds) (by decide) (by decide))
theorem finSlots : NatWitnessFin.Slots finContext :=
  NatWitnessFin.publishedSlots _ _ (by have := natAfterPow; keepWitnessRead)
theorem reachesFinVal : Admits finValPrior finValContext := by
  witnessPoint reachesFin (NatWitnessFin.projStep finSlots)

scoped macro "readWitnessPow" g:term : tactic => `(tactic| (
  have num : NatWitnessOfNat.NumeralSlots $g := by readWitnessNumerals
  have hp : hPowProjContext.1.constType 321 3 NatWitnessHPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hi : hPowInstContext.1.constType 322 2 NatWitnessHPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have pi : powInstContext.1.constType 317 1 NatWitnessPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have ni : natPowInstContext.1.constType 313 0 NatWitnessNatPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨num.basis.nat.former,by readWitnessOut,numeralTyped num rfl rfl rfl 2 NaturalLiteral.boundedTwo,
    by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead⟩))

theorem reachesBitVec : Admits bitVecPrior bitVecContext := by
  let roles := Reserved.roles (canonical finValPrior)
  have read : NatWitnessBitVec.Needs roles finValContext := by
    refine ⟨by have := natAfterPow; keepWitnessRead,.inl finSlots.former,?_⟩
    intro es
    exact NatWitnessBitVec.powTyped (by readWitnessPow
      (withTypes (withColumns finValContext NatWitnessBitVec.block roles) NatWitnessBitVec.block roles es))
  witnessFamily reachesFinVal (NatWitnessBitVec.familyStep _ _ read (by decide) (by decide))

abbrev listPrior := .family Example.ListStringSlots.block :: bitVecPrior
abbrev listContext := published (Reserved.roles (canonical bitVecPrior)) bitVecContext Example.ListStringSlots.block

theorem reachesList : Admits listPrior listContext := by
  open Example.ListStringSlots in
  witnessFamily reachesBitVec (.recursive member (certificate (by decide)) (by decide) (by decide) rfl typeBounds ruleBounds)

theorem bitVecAndListNames :
    canonical listPrior 280 = some NatWitnessBitVec.name ∧
    canonical listPrior 200 = some ConLeche.listName := by decide

end VLean.TermAdmission.StringWitnessFinPrefix
