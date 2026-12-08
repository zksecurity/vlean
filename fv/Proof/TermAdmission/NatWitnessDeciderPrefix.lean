/- The equality decider context shared by the remaining Nat certificates. -/
import Proof.TermAdmission.NatWitnessModDivClasses
import Proof.TermAdmission.NatWitnessBoolEq
import Proof.TermAdmission.NatWitnessFixEager
import Proof.TermAdmission.NatWitnessInvImage

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatWitnessDeciderPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open BoolWitness (choice)

abbrev initPrior := NatWitnessModDivClasses.Div.hinstPrior
abbrev initContext := NatWitnessModDivClasses.Div.hinstContext

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)
local macro "boolReads" : tactic => `(tactic|
  (let r := NatDivPrefix.boolReads
   exact ⟨by have := r.choiceType; keepRead,by have := r.low; keepRead,
          by have := r.high; keepRead,by have := r.recursor; keepRead⟩))

private theorem unitTy : NatPredWitness.unitContext.1.constType 22 0 (.sort L) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem unitVal : NatPredWitness.unitCtorContext.1.constType 23 0 (.const 22 []) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem boolCasesTy : NatDivPrefix.casesContext.1.constType 157 1 NatBoolCases.casesType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem boolReflectsTy : NatDivPrefix.reflectsContext.1.constType 159 0
    (.pi choice (.pi (.sort .zero) (.sort .zero))) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem eqType : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem natBeqType : NatDivComparePrefix.beqContext.1.constType 26 0 NatBeqPoint.beqType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

abbrev NotPrior := .point NatWitnessBoolOps.notPoint :: initPrior
abbrev NotContext := publishPoint initContext NatWitnessBoolOps.notPoint

theorem reachesNot : Admits NotPrior NotContext := by
  let r := NatWitnessModDivClasses.Div.reachesHInst
  exact .point r (freshName (by decide)) (NatWitnessBoolOps.notStep ⟨by boolReads,rfl,rfl⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessBoolOps.notPoint).name ∉ Reserved.protectedNames) h).elim))

abbrev MatchPrior := .point NatWitnessBoolEq.matchPoint :: NotPrior
abbrev MatchContext := publishPoint NotContext NatWitnessBoolEq.matchPoint

theorem reachesMatch : Admits MatchPrior MatchContext := by
  let r := reachesNot
  exact .point r (freshName (by decide)) (NatWitnessBoolEq.matchStep
    ⟨by boolReads,by have := unitTy; keepRead,by have := unitVal; keepRead,by have := boolCasesTy; keepRead⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessBoolEq.matchPoint).name ∉ Reserved.protectedNames) h).elim))

abbrev BeqPrior := .point NatWitnessBoolEq.beqPoint :: MatchPrior
abbrev BeqContext := publishPoint MatchContext NatWitnessBoolEq.beqPoint

theorem reachesBeq : Admits BeqPrior BeqContext := by
  let r := reachesMatch
  exact .point r (freshName (by decide)) (NatWitnessBoolEq.beqStep
    ⟨by boolReads,by have := unitTy; keepRead,.inr ⟨rfl,rfl,rfl⟩,.inl (.inr ⟨rfl,rfl,rfl⟩),rfl,rfl⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessBoolEq.beqPoint).name ∉ Reserved.protectedNames) h).elim))

abbrev AndPrior := .point NatWitnessBoolOps.andPoint :: BeqPrior
abbrev AndContext := publishPoint BeqContext NatWitnessBoolOps.andPoint

theorem reachesAnd : Admits AndPrior AndContext := by
  let r := reachesBeq
  exact .point r (freshName (by decide)) (NatWitnessBoolOps.andStep ⟨by boolReads,rfl,rfl⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessBoolOps.andPoint).name ∉ Reserved.protectedNames) h).elim))

abbrev OrPrior := .point NatWitnessBoolOps.orPoint :: AndPrior
abbrev OrContext := publishPoint AndContext NatWitnessBoolOps.orPoint

theorem reachesOr : Admits OrPrior OrContext := by
  let r := reachesAnd
  exact .point r (freshName (by decide)) (NatWitnessBoolOps.orStep ⟨by boolReads,rfl,rfl⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessBoolOps.orPoint).name ∉ Reserved.protectedNames) h).elim))

abbrev AliasPrior := .point NatWitnessDecEqAlias.point :: OrPrior
abbrev AliasContext := publishPoint OrContext NatWitnessDecEqAlias.point

theorem reachesAlias : Admits AliasPrior AliasContext := by
  let r := reachesOr
  let f := NatDivTheoremPrefix.fuelSupportAt.order.dec.decF
  exact .point r (freshName (by decide)) (NatWitnessDecEqAlias.step ⟨by have := eqType; keepRead,by keepRead⟩
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessDecEqAlias.point).name ∉ Reserved.protectedNames) h).elim))

private theorem boolBeqType : BeqContext.1.constType 198 0 NatWitnessBoolOps.binaryType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

local macro "eqReads" : tactic => `(tactic|
  (let q := NatDivTheoremPrefix.fuelSupportAt.order.dec
   refine ⟨?_,?_,by have := eqType; keepRead,by have := boolReflectsTy; keepRead,
     by have := q.decF; keepRead,by have := q.decC; keepRead⟩
   · first
     | (have := NatDivisionWitness.matchNat.former; keepRead; done)
     | (have := NatDivPrefix.boolReads.choiceType; keepRead; done)
   · first
     | (have := natBeqType; keepRead; done)
     | (have := boolBeqType; keepRead; done)))

abbrev NatProxyPrior := .point (NatWitnessDecEq.proxy false) :: AliasPrior
abbrev NatProxyContext := publishPoint AliasContext (NatWitnessDecEq.proxy false)

theorem reachesNatProxy : Admits NatProxyPrior NatProxyContext := by
  let r := reachesAlias
  exact .point r (freshName (by decide)) (NatWitnessDecEq.proxyStep (by eqReads)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.proxy false)).name ∉ Reserved.protectedNames) h).elim))

abbrev NatProofPrior := .point (NatWitnessDecEq.proofPoint false) :: NatProxyPrior
abbrev NatProofContext := publishPoint NatProxyContext (NatWitnessDecEq.proofPoint false)

theorem reachesNatProof : Admits NatProofPrior NatProofContext := by
  let r := reachesNatProxy
  exact .point r (freshName (by decide)) (NatWitnessDecEq.proofStep (by eqReads) (.inr ⟨rfl,rfl,rfl⟩)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.proofPoint false)).name ∉ Reserved.protectedNames) h).elim))

abbrev NatDecPrior := .point (NatWitnessDecEq.decPoint false) :: NatProofPrior
abbrev NatDecContext := publishPoint NatProofContext (NatWitnessDecEq.decPoint false)

theorem reachesNatDec : Admits NatDecPrior NatDecContext := by
  let r := reachesNatProof
  exact .point r (freshName (by decide)) (NatWitnessDecEq.decStep (by eqReads) (.inr ⟨rfl,rfl,rfl⟩)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.decPoint false)).name ∉ Reserved.protectedNames) h).elim))

abbrev BoolProxyPrior := .point (NatWitnessDecEq.proxy true) :: NatDecPrior
abbrev BoolProxyContext := publishPoint NatDecContext (NatWitnessDecEq.proxy true)

theorem reachesBoolProxy : Admits BoolProxyPrior BoolProxyContext := by
  let r := reachesNatDec
  exact .point r (freshName (by decide)) (NatWitnessDecEq.proxyStep (by eqReads)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.proxy true)).name ∉ Reserved.protectedNames) h).elim))

abbrev BoolProofPrior := .point (NatWitnessDecEq.proofPoint true) :: BoolProxyPrior
abbrev BoolProofContext := publishPoint BoolProxyContext (NatWitnessDecEq.proofPoint true)

theorem reachesBoolProof : Admits BoolProofPrior BoolProofContext := by
  let r := reachesBoolProxy
  exact .point r (freshName (by decide)) (NatWitnessDecEq.proofStep (by eqReads) (.inr ⟨rfl,rfl,rfl⟩)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.proofPoint true)).name ∉ Reserved.protectedNames) h).elim))

abbrev BoolDecPrior := .point (NatWitnessDecEq.decPoint true) :: BoolProofPrior
abbrev BoolDecContext := publishPoint BoolProofContext (NatWitnessDecEq.decPoint true)

theorem reachesBoolDec : Admits BoolDecPrior BoolDecContext := by
  let r := reachesBoolProof
  exact .point r (freshName (by decide)) (NatWitnessDecEq.decStep (by eqReads) (.inr ⟨rfl,rfl,rfl⟩)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEq.decPoint true)).name ∉ Reserved.protectedNames) h).elim))

private theorem aliasTy : AliasContext.1.constType 131 1 (NatWitnessDecEqAlias.typeAt (.param 0)) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem aliasVal : AliasContext.1.constValue 131 (NatWitnessDecEqAlias.valueAt (.param 0)) 0 :=
  .inr ⟨rfl,rfl⟩
private theorem natDecTy : NatDecContext.1.constType 127 0 (NatWitnessDecEq.decType false) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem boolDecTy : BoolDecContext.1.constType 130 0 (NatWitnessDecEq.decType true) 0 :=
  .inr ⟨rfl,rfl,rfl⟩

local macro "instanceReads" : tactic => `(tactic|
  (refine ⟨by have := aliasTy; keepRead,by have := aliasVal; keepRead,rfl,rfl,?_,?_⟩
   · first
     | (have := NatDivisionWitness.matchNat.former; keepRead; done)
     | (have := NatDivPrefix.boolReads.choiceType; keepRead; done)
   · first | (have := natDecTy; keepRead; done) | (have := boolDecTy; keepRead; done)))

abbrev NatInstPrior := .point (NatWitnessDecEqAlias.instancePoint false) :: BoolDecPrior
abbrev NatInstContext := publishPoint BoolDecContext (NatWitnessDecEqAlias.instancePoint false)

theorem reachesNatInst : Admits NatInstPrior NatInstContext := by
  let r := reachesBoolDec
  exact .point r (freshName (by decide)) (NatWitnessDecEqAlias.instanceStep (by instanceReads)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEqAlias.instancePoint false)).name ∉ Reserved.protectedNames) h).elim))

abbrev BoolInstPrior := .point (NatWitnessDecEqAlias.instancePoint true) :: NatInstPrior
abbrev BoolInstContext := publishPoint NatInstContext (NatWitnessDecEqAlias.instancePoint true)

theorem reachesBoolInst : Admits BoolInstPrior BoolInstContext := by
  let r := reachesNatInst
  exact .point r (freshName (by decide)) (NatWitnessDecEqAlias.instanceStep (by instanceReads)
    (freshIndex r (by decide)) (fun h => ((by decide : ((NatWitnessDecEqAlias.instancePoint true)).name ∉ Reserved.protectedNames) h).elim))

abbrev InvImagePrior := .point NatWitnessInvImage.point :: BoolInstPrior
abbrev InvImageContext := publishPoint BoolInstContext NatWitnessInvImage.point

theorem reachesInvImage : Admits InvImagePrior InvImageContext := by
  let r := reachesBoolInst
  exact .point r (freshName (by decide)) (NatWitnessInvImage.step
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessInvImage.point).name ∉ Reserved.protectedNames) h).elim))

private theorem eagerReads : NatWitnessFixEager.Slots InvImageContext := by
  let b := NatDivPrefix.boolReads
  let n := NatDivisionWitness.matchNat
  have nslots : NatAddWitnessCases.NatSlots InvImageContext :=
    ⟨by have := n.former; keepRead,by have := n.zero; keepRead,by have := n.succ; keepRead,
      by have := n.recursor; keepRead⟩
  have ite : NatDivisionModPrefix.iteContext.1.constType 132 1 NatModuloBranch.iteType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact ⟨nslots,by have := b.choiceType; keepRead,by have := b.high; keepRead,
    by have := natBeqType; keepRead,by have := eqType; keepRead,by keepRead,.inl (.inr ⟨rfl,rfl,rfl⟩),by instanceReads⟩

abbrev EagerPrior := .point NatWitnessFixEager.point :: InvImagePrior
abbrev EagerContext := publishPoint InvImageContext NatWitnessFixEager.point

theorem reachesEager : Admits EagerPrior EagerContext := by
  let r := reachesInvImage
  exact .point r (freshName (by decide)) (NatWitnessFixEager.step eagerReads
    (freshIndex r (by decide)) (fun h => ((by decide : (NatWitnessFixEager.point).name ∉ Reserved.protectedNames) h).elim))

theorem authenticated :
    canonical EagerPrior 127 = some (ConLeche.natName.str "decEq") ∧
    canonical EagerPrior 130 = some (ConLeche.boolName.str "decEq") ∧
    canonical EagerPrior 194 = some (.str .anonymous "instDecidableEqNat") ∧
    canonical EagerPrior 195 = some (.str .anonymous "instDecidableEqBool") ∧
    canonical EagerPrior 234 = some (.str .anonymous "InvImage") ∧
    canonical EagerPrior 235 = some NatWitnessFixEager.name := by decide

end VLean.TermAdmission.NatWitnessDeciderPrefix
