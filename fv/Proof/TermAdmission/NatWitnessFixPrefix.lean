/- The admitted prelude through the theorem dependencies of Nat.fix.go.
   The witness copies proof types, not proof terms, at theorem addresses. -/
import Proof.TermAdmission.NatWitnessDeciderPrefix
import Proof.TermAdmission.NatWitnessFixProofs
import Proof.TermAdmission.NatWitnessPSigmaNat

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatWitnessFixPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivisionWitness (numeralTyped)
open NatWitnessDeciderPrefix (EagerPrior EagerContext reachesEager)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev pairPrior := .family PSigmaBlock.block :: EagerPrior
abbrev pairContext := published (Reserved.roles (canonical EagerPrior)) EagerContext PSigmaBlock.block
abbrev casesPrior := .point PSigmaCasesOn.casesPoint :: pairPrior
abbrev casesContext := publishPoint pairContext PSigmaCasesOn.casesPoint

theorem reachesPair : Admits pairPrior pairContext := by
  refine .family reachesEager ?_ ?_ (fun _ _ _ => PSigmaBlock.matched _) (PSigmaBlock.familyStep _ _ _)
  · intro e mem
    change e ∈ [PSigmaBlock.fe,PSigmaBlock.ce,PSigmaBlock.re] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesEager (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ [PSigmaBlock.fe,PSigmaBlock.ce,PSigmaBlock.re] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

theorem pairFormer : pairContext.1.constType 230 2 PSigmaBlock.psigmaFormer 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem pairCtor : pairContext.1.constType 231 2 (PSigmaBlock.psigmaCtor 230) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem pairRec : pairContext.1.constType 232 3 PSigmaBlock.recTy 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesPair (freshName (by decide))
    (PSigmaCasesOn.casesStepFor pairPrior pairFormer pairCtor pairRec (freshIndex reachesPair (by decide)))

local macro "orderReads" : tactic => `(tactic|
  (let s := NatDivTheoremPrefix.fuelSupportAt.order
   let leS := s.leUnfold
   let ltS := s.ltUnfold
   refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_,
     ⟨⟨?_,?_,?_,rfl,?_,?_⟩,?_,?_,rfl,rfl,?_,?_,rfl,rfl⟩,
     ⟨⟨?_,?_,?_,rfl,?_,?_⟩,?_,?_,rfl,rfl,?_,?_,rfl,rfl⟩,
     ?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
   · have := s.dec.le.nat; keepRead
   · have := s.dec.le.bool; keepRead
   · have := s.dec.le.refl; keepRead
   · have := s.dec.le.ble; keepRead
   · have := s.dec.le.leFormer; keepRead
   · have := s.dec.le.leInst; keepRead
   · have := s.dec.decF; keepRead
   · have := s.dec.decC; keepRead
   · have := s.dec.proof; keepRead
   · have := s.decLe; keepRead
   · have := s.ltFormer; keepRead
   · have := s.ltInst; keepRead
   · have := leS.cls.data; keepRead
   · have := leS.cls.parent; keepRead
   · have := leS.cls.fields; keepRead
   · have := leS.cls.former; keepRead
   · have := leS.cls.ctor; keepRead
   · have := leS.projType; keepRead
   · have := leS.projValue; keepRead
   · have := leS.instType; keepRead
   · have := leS.instValue; keepRead
   · have := ltS.cls.data; keepRead
   · have := ltS.cls.parent; keepRead
   · have := ltS.cls.fields; keepRead
   · have := ltS.cls.former; keepRead
   · have := ltS.cls.ctor; keepRead
   · have := ltS.projType; keepRead
   · have := ltS.projValue; keepRead
   · have := ltS.instType; keepRead
   · have := ltS.instValue; keepRead
   · have := s.natLtValue; keepRead
   · have := s.natLtType; keepRead
   · have := s.succTy; keepRead))

local macro "numeralReads" n:term : tactic => `(tactic|
  (let s := NatPredWitness.numeralSlots
   exact ⟨⟨$n,by have := s.basis.data; keepRead,by have := s.basis.parent; keepRead,
       by have := s.basis.fields; keepRead,rfl,by have := s.basis.former; keepRead,by have := s.basis.ctor; keepRead⟩,
     by have := s.projTypeAt; keepRead,by have := s.instTypeAt; keepRead,
     by have := s.projValueAt; keepRead,by have := s.instValueAt; keepRead,rfl,rfl,rfl,rfl⟩))

private theorem eagerTy : EagerContext.1.constType 235 0 (.pi N N) 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem falseTy : NatDivPrefix.falseContext.1.constType 153 0 (.sort .zero) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem invTy : NatWitnessDeciderPrefix.InvImageContext.1.constType 234 2
    (NatWitnessInvImage.typeAt (.param 0) (.param 1)) 0 := .inr ⟨rfl,rfl,rfl⟩

local macro "fixReads" g:ident : tactic => `(tactic|
  (let raw := NatDivisionWitness.matchNat
   have n : NatAddWitnessCases.NatSlots $g :=
     ⟨by have := raw.former; keepRead,by have := raw.zero; keepRead,
       by have := raw.succ; keepRead,by have := raw.recursor; keepRead⟩
   have num : NatWitnessOfNat.NumeralSlots $g := by numeralReads n
   let os := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
   have out : NatWitnessOutParam.Slots $g := ⟨by have := os.type; keepRead,by have := os.value; keepRead,rfl,rfl⟩
   let cls := NatDivisionWitness.matchAdd
   exact ⟨⟨n,by orderReads,by have := invTy; keepRead⟩,by have := falseTy; keepRead,
     by have := eagerTy; keepRead,numeralTyped num rfl rfl rfl 1 NaturalLiteral.boundedOne,
     NatDivTheoremPrefix.typedAddAt (by have := cls.hProjType; keepRead) (by have := cls.hInstType; keepRead)
       (by have := cls.instType; keepRead) out⟩))

open NatWitnessFixProofs (zeroProof stepProof startProof zeroProxy stepProxy startProxy)

abbrev zeroProxyPrior := .point zeroProxy :: casesPrior
abbrev zeroProxyContext := publishPoint casesContext zeroProxy

theorem reachesZeroProxy : Admits zeroProxyPrior zeroProxyContext := by
  let r := reachesCases
  have slots : NatWitnessFixProofs.Slots casesContext := by fixReads casesContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.zeroFormed slots)
    (fun h => ((by decide : zeroProxy.name ∉ Reserved.protectedNames) h).elim))

abbrev zeroProofPrior := .point zeroProof :: zeroProxyPrior
abbrev zeroProofContext := publishPoint zeroProxyContext zeroProof

theorem reachesZeroProof : Admits zeroProofPrior zeroProofContext := by
  let r := reachesZeroProxy
  have slots : NatWitnessFixProofs.Slots zeroProxyContext := by fixReads zeroProxyContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.zeroFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.zeroLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : zeroProof.name ∉ Reserved.protectedNames) h).elim))

abbrev stepProxyPrior := .point stepProxy :: zeroProofPrior
abbrev stepProxyContext := publishPoint zeroProofContext stepProxy

theorem reachesStepProxy : Admits stepProxyPrior stepProxyContext := by
  let r := reachesZeroProof
  have slots : NatWitnessFixProofs.Slots zeroProofContext := by fixReads zeroProofContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.stepFormed slots)
    (fun h => ((by decide : stepProxy.name ∉ Reserved.protectedNames) h).elim))

abbrev stepProofPrior := .point stepProof :: stepProxyPrior
abbrev stepProofContext := publishPoint stepProxyContext stepProof

theorem reachesStepProof : Admits stepProofPrior stepProofContext := by
  let r := reachesStepProxy
  have slots : NatWitnessFixProofs.Slots stepProxyContext := by fixReads stepProxyContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.stepFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.stepLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : stepProof.name ∉ Reserved.protectedNames) h).elim))

abbrev startProxyPrior := .point startProxy :: stepProofPrior
abbrev startProxyContext := publishPoint stepProofContext startProxy

theorem reachesStartProxy : Admits startProxyPrior startProxyContext := by
  let r := reachesStepProof
  have slots : NatWitnessFixProofs.Slots stepProofContext := by fixReads stepProofContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.startFormed slots)
    (fun h => ((by decide : startProxy.name ∉ Reserved.protectedNames) h).elim))

abbrev startProofPrior := .point startProof :: startProxyPrior
abbrev startProofContext := publishPoint startProxyContext startProof

theorem reachesStartProof : Admits startProofPrior startProofContext := by
  let r := reachesStartProxy
  have slots : NatWitnessFixProofs.Slots startProxyContext := by fixReads startProxyContext
  exact .point r (freshName (by decide)) (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.startFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.startLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : startProof.name ∉ Reserved.protectedNames) h).elim))

theorem finalReads : NatWitnessFixProofs.Slots startProofContext := by fixReads startProofContext

theorem proofNames :
    canonical startProofPrior 236 = some NatWitnessFixProofs.zeroKey ∧
    canonical startProofPrior 238 = some NatWitnessFixProofs.stepKey ∧
    canonical startProofPrior 240 = some NatWitnessFixProofs.startKey ∧
    canonical startProofPrior 233 = some PSigmaCasesOn.casesName := by decide

end VLean.TermAdmission.NatWitnessFixPrefix
