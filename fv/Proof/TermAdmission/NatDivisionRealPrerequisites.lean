/- Early admission of the proof-irrelevance and Nat comparison dependencies. -/
import Proof.TermAdmission.NatDivisionRealCorePrefix
import Proof.TermAdmission.NatDivisionRealProofIrrelevance
import Proof.TermAdmission.NatZeroLeReal
import Proof.TermAdmission.NatRealLeSucc

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace VLean.TermAdmission.NatDivRealPrereq
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealCorePrefix (casesBelowPrior casesBelowContext reachesCasesBelow)
open Core.Families.Example.Equality.Relocated renaming member → eqMember, constructor → eqCtor
open Core.Families.Example.Natural (N L S)

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl)

private theorem eqRecData :
    NatDivRealBasis.eqContext.1.recData 172 4 1 0 :=
  .inr ⟨eqMember,.head _,rfl,rfl,rfl⟩
private theorem eqRecK : NatDivRealBasis.eqContext.2.recK 172 2 0 :=
  .inr ⟨eqMember,.head _,rfl,rfl,rfl⟩
private theorem eqParent : NatDivRealBasis.eqContext.2.ctorOf 171 170 0 :=
  .inr ⟨eqMember,.head _,eqCtor,rfl,rfl,rfl⟩
private theorem eqData : NatDivRealBasis.eqContext.2.ctorData 171 2 0 0 :=
  .inr ⟨eqMember,.head _,eqCtor,.head _,rfl,rfl,rfl⟩
private theorem eqItem :
    NatDivRealBasis.eqContext.2.recItem 172 0 0 171 eqCtor.rhs :=
  .inr ⟨eqMember,.head _,eqCtor,rfl,rfl,rfl,rfl,rfl⟩

abbrev eqOfHeq := NatProofEqOfHeq.point 967
abbrev eqOfHeqPrior := .point eqOfHeq :: casesBelowPrior
abbrev eqOfHeqContext := publishPoint casesBelowContext eqOfHeq

theorem reachesEqOfHeq : Admits eqOfHeqPrior eqOfHeqContext := by
  have s : NatProofEqOfHeq.Reads casesBelowContext := by
    have := eqRecData
    have := eqRecK
    have := eqParent
    have := eqData
    have := eqItem
    constructor <;> readSlot
  exact .point reachesCasesBelow (freshName (by decide)) (NatProofEqOfHeq.step s
    (freshIndex reachesCasesBelow (by decide)) (fun h => ((by decide : eqOfHeq.name ∉ Reserved.protectedNames) h).elim))

end VLean.TermAdmission.NatDivRealPrereq
