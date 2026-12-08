import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatAddWitnessPrefix
import Proof.TermAdmission.NatAddWitnessBelow
import Proof.TermAdmission.NatAddWitnessCases
import Proof.TermAdmission.HistoryNames

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddWitness
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L recType)

abbrev pprodPrior : List Declaration := .family PProdBlock.block :: punitPrior
abbrev pprodContext : Context :=
  published (Reserved.roles (canonical punitPrior)) punitContext PProdBlock.block

theorem freshIndex {prior : List Declaration} {G : Context} (h : Admits prior G)
    {i : Nat} (unused : i ∉ (historyEntries prior).map Prod.fst) : Fresh G i := by
  intro u t q typed
  obtain ⟨name,mem⟩ := (typeInHistory h i).mp ⟨u,t,q,typed⟩
  exact unused (List.mem_map_of_mem (f := Prod.fst) mem)

theorem freshName {prior : List Declaration} {p : Point}
    (unused : p.name ∉ (historyEntries prior).map Prod.snd) : NewNames prior (.point p) := by
  intro c hc d hd old ho equal
  have eq : c = (p.index,p.name) := List.mem_singleton.mp hc
  subst c
  apply unused
  have source : old ∈ historyEntries prior := List.mem_flatMap.mpr ⟨d,hd,ho⟩
  have hit := List.mem_map_of_mem (f := Prod.snd) source
  change p.name = old.2 at equal
  rwa [equal]

theorem belowSlots : NatAddBelow.Slots pprodContext := by
  refine ⟨.inl (.inl NaturalLiteral.typedFormer), .inl (.inl NaturalLiteral.typedRec),?_,?_⟩
  · exact .inl (.inr ⟨PUnitBlock.fe,.head _,rfl,rfl,rfl⟩)
  · exact .inr ⟨PProdBlock.fe,.head _,rfl,rfl,rfl⟩

abbrev belowPrior : List Declaration := .point NatAddBelow.point :: pprodPrior
abbrev belowContext : Context := publishPoint pprodContext NatAddBelow.point

theorem reachesBelow : Admits belowPrior belowContext :=
  .point reachesPProd (freshName (by decide)) (NatAddBelow.step belowSlots (freshIndex reachesPProd (by decide))).dispatch

theorem belowCanonical : canonical belowPrior NatAddBelow.point.index = some NatAddBelow.point.name := by decide


open NatAddWitnessCases

theorem natSlotsPProd : NatSlots pprodContext :=
  (natSlotsBefore.published _ PUnitBlock.block).published _ PProdBlock.block

theorem natSlotsBelow : NatSlots belowContext := natSlotsPProd.point NatAddBelow.point

abbrev casesPrior : List Declaration := .point casesPoint :: belowPrior
abbrev casesContext : Context := publishPoint belowContext casesPoint

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesBelow (freshName (by decide)) (casesStepFor belowPrior natSlotsBelow
    (freshIndex reachesBelow (by decide))).dispatch

abbrev matchPrior : List Declaration := .point matchPoint :: casesPrior
abbrev matchContext : Context := publishPoint casesContext matchPoint

theorem reachesMatch : Admits matchPrior matchContext :=
  .point reachesCases (freshName (by decide)) (matchStepFor casesPrior (natSlotsBelow.point casesPoint)
    (casesAfter belowContext) (freshIndex reachesCases (by decide))).dispatch

theorem casesCanonical : canonical matchPrior casesPoint.index = some casesPoint.name := by decide
theorem matchCanonical : canonical matchPrior matchPoint.index = some matchPoint.name := by decide

end VLean.TermAdmission.NatAddWitness
