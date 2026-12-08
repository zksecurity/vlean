/- Publish the exact multiplication class instances read by the exported
   positivity proof, on top of the standard-axiom string prefix. -/
import Proof.TermAdmission.StringRealListPrefix
import Proof.TermAdmission.NatWitnessHMul

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace VLean.TermAdmission.StringRealMulClasses
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringRealListPrefix (brecPrior brecContext reachesBrec)
open scoped StringRealNatPrefix StringRealCharPrefix
open NatAddWitness (freshIndex freshName)
open CharStandard (freshFamily newFamily)

local macro "admitFamily" r:ident s:term : tactic => `(tactic|
  exact .family $r (freshFamily $r (by decide)) (newFamily (by decide)) (fun _ _ _ => by decide) $s)
local macro "admitPoint" r:ident s:term : tactic => `(tactic|
  exact .point $r (freshName (by decide)) ($s (freshIndex $r (by decide)) (by decide)))

abbrev mulPrior := .family NatWitnessMul.block :: brecPrior
abbrev mulContext := published (Reserved.roles (canonical brecPrior)) brecContext NatWitnessMul.block
abbrev mulProjPrior := .point NatWitnessMul.projPoint :: mulPrior
abbrev mulProjContext := publishPoint mulContext NatWitnessMul.projPoint
abbrev mulInst := NatWitnessMul.instPoint 35
abbrev mulInstPrior := .point mulInst :: mulProjPrior
abbrev mulInstContext := publishPoint mulProjContext mulInst
abbrev hmulPrior := .family NatWitnessHMul.block :: mulInstPrior
abbrev hmulContext := published (Reserved.roles (canonical mulInstPrior)) mulInstContext NatWitnessHMul.block
abbrev hmulProjPrior := .point NatWitnessHMul.projPoint :: hmulPrior
abbrev hmulProjContext := publishPoint hmulContext NatWitnessHMul.projPoint
abbrev hmulInstPrior := .point NatWitnessHMul.instPoint :: hmulProjPrior
abbrev hmulInstContext := publishPoint hmulProjContext NatWitnessHMul.instPoint

theorem reachesMul : Admits mulPrior mulContext := by
  admitFamily reachesBrec (NatWitnessMul.familyStep _ _)

theorem mulSlots : NatWitnessMul.Slots mulContext := NatWitnessMul.publishedSlots _ _

theorem reachesMulProj : Admits mulProjPrior mulProjContext := by
  admitPoint reachesMul (NatWitnessMul.projStep mulSlots)

theorem reachesMulInst : Admits mulInstPrior mulInstContext := by
  have n := NatAddWitnessCases.natSlotsBefore.former
  have m : StringRealNatPrefix.mulContext.1.constType 35 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessMul.InstSlots 35 mulProjContext :=
    ⟨mulSlots.point (by decide),by keepWitnessRead,by keepWitnessRead⟩
  admitPoint reachesMulProj (NatWitnessMul.instStep s)

theorem reachesHMul : Admits hmulPrior hmulContext := by
  admitFamily reachesMulInst (NatWitnessHMul.familyStep _ _ (by readWitnessOut) (by decide))

theorem hmulSlots : NatWitnessHMul.Slots hmulContext := NatWitnessHMul.publishedSlots _ _

theorem reachesHMulProj : Admits hmulProjPrior hmulProjContext := by
  admitPoint reachesHMul (NatWitnessHMul.projStep (by readWitnessOut) hmulSlots)

theorem reachesHMulInst : Admits hmulInstPrior hmulInstContext := by
  have f := mulSlots.former
  have p : mulProjContext.1.constType 85 1 NatWitnessMul.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessHMul.InstSlots hmulProjContext :=
    ⟨hmulSlots.point (by decide),by readWitnessOut,by keepWitnessRead,by keepWitnessRead⟩
  admitPoint reachesHMulProj (NatWitnessHMul.instStep s)

end VLean.TermAdmission.StringRealMulClasses
