/- The exact theorem and Decidable instance dependencies of Char.ofNat.
   The separate witnesses replace only theorem proof terms. -/
import Proof.TermAdmission.StringWitnessCharPrefix
import Proof.TermAdmission.NatWitnessCharThms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessCharTheoremPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix
open StringWitnessCharPrefix (charPrior charContext reachesChar andContext orContext validNatContext)
open StringWitnessUIntPrefix (sizeContext readU32Nat)
open NatWitnessCharThms (boundWitness boundThm p1Witness p1Thm p2Witness p2Thm)
open NatWitnessCharAux (privPoint)

local macro "readDecInst" : tactic => `(tactic| (
  have df : NatDivPrefix.decContext.1.constType 162 0 DecidableClass.formerType 0 :=
    .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have dc : NatDivPrefix.decContext.1.constType 163 0 DecidableClass.ctorType 0 :=
    .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  have dp : NatDivPrefix.decideContext.1.constType 165 0 DecidableClass.projType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have rf : NatDivPrefix.reflectsContext.1.constType 159 0
      (.pi (.const 15 []) (.pi (.sort .zero) (.sort .zero))) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have a : andContext.1.constType 334 0 NatWitnessAnd.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have o : orContext.1.constType 337 0 NatWitnessOr.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have ao : NatWitnessDeciderPrefix.AndContext.1.constType 199 0 NatWitnessBoolOps.binaryType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have oo : NatWitnessDeciderPrefix.OrContext.1.constType 220 0 NatWitnessBoolOps.binaryType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact ⟨by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,
    by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead⟩))

abbrev decAndAPrior := .point NatWitnessDecInst.And.witnessPoint :: charPrior
abbrev decAndAContext := publishPoint charContext NatWitnessDecInst.And.witnessPoint
abbrev decAndTPrior := .point NatWitnessDecInst.And.thmPoint :: decAndAPrior
abbrev decAndTContext := publishPoint decAndAContext NatWitnessDecInst.And.thmPoint
abbrev decAndPrior := .point NatWitnessDecInst.And.instPoint :: decAndTPrior
abbrev decAndContext := publishPoint decAndTContext NatWitnessDecInst.And.instPoint
abbrev decOrAPrior := .point NatWitnessDecInst.Or.witnessPoint :: decAndPrior
abbrev decOrAContext := publishPoint decAndContext NatWitnessDecInst.Or.witnessPoint
abbrev decOrTPrior := .point NatWitnessDecInst.Or.thmPoint :: decOrAPrior
abbrev decOrTContext := publishPoint decOrAContext NatWitnessDecInst.Or.thmPoint
abbrev decOrPrior := .point NatWitnessDecInst.Or.instPoint :: decOrTPrior
abbrev decOrContext := publishPoint decOrTContext NatWitnessDecInst.Or.instPoint

theorem reachesAndA : Admits decAndAPrior decAndAContext := by
  witnessPoint reachesChar (NatWitnessDecInst.And.witnessStep (by readDecInst))
theorem reachesAndT : Admits decAndTPrior decAndTContext := by
  witnessPoint reachesAndA (NatWitnessDecInst.And.thmStep (G := decAndAContext) (by readDecInst) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesDecAnd : Admits decAndPrior decAndContext := by
  witnessPoint reachesAndT (NatWitnessDecInst.And.instStep (G := decAndTContext) (by readDecInst) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesOrA : Admits decOrAPrior decOrAContext := by
  witnessPoint reachesDecAnd (NatWitnessDecInst.Or.witnessStep (by readDecInst))
theorem reachesOrT : Admits decOrTPrior decOrTContext := by
  witnessPoint reachesOrA (NatWitnessDecInst.Or.thmStep (G := decOrAContext) (by readDecInst) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesDecOr : Admits decOrPrior decOrContext := by
  witnessPoint reachesOrT (NatWitnessDecInst.Or.instStep (G := decOrTContext) (by readDecInst) (.inr ⟨rfl,rfl,rfl⟩))

abbrev boundAPrior := .point boundWitness :: decOrPrior
abbrev boundAContext := publishPoint decOrContext boundWitness
abbrev boundPrior := .point boundThm :: boundAPrior
abbrev boundContext := publishPoint boundAContext boundThm
abbrev privPrior := .point privPoint :: boundPrior
abbrev privContext := publishPoint boundContext privPoint
abbrev p1APrior := .point p1Witness :: privPrior
abbrev p1AContext := publishPoint privContext p1Witness
abbrev p1Prior := .point p1Thm :: p1APrior
abbrev p1Context := publishPoint p1AContext p1Thm
abbrev p2APrior := .point p2Witness :: p1Prior
abbrev p2AContext := publishPoint p1Context p2Witness
abbrev p2Prior := .point p2Thm :: p2APrior
abbrev p2Context := publishPoint p2AContext p2Thm

private theorem validNatTy : validNatContext.1.constType 333 0 NatWitnessValidChar.natType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem sizeTy : sizeContext.1.constType 330 0 N 0 := .inr ⟨rfl,rfl,rfl⟩

local macro "readBound" : tactic => `(tactic|
  exact ⟨by readWitnessFinNeeds,by have := validNatTy; keepWitnessRead,by have := sizeTy; keepWitnessRead⟩)

theorem reachesBoundA : Admits boundAPrior boundAContext := by
  witnessPoint reachesDecOr (NatWitnessCharThms.boundWitnessStep (by readBound))
theorem reachesBound : Admits boundPrior boundContext := by
  witnessPoint reachesBoundA (NatWitnessCharThms.boundThmStep (G := boundAContext) (by readBound) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesPrivate : Admits privPrior privContext := by
  have slots : NatWitnessCharAux.PrivSlots boundContext :=
    ⟨by readWitnessFinNeeds,by have := validNatTy; keepWitnessRead,by have := sizeTy; keepWitnessRead,
      .inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesBound (NatWitnessCharAux.privStep slots)

scoped macro "witnessNatSupport" g:term : tactic => `(tactic| (
  have n : NatAddWitnessCases.NatSlots $g := by readWitnessNat
  exact ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩))

local macro "readProof1" g:term : tactic => `(tactic|
  exact ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,by witnessNatSupport $g,by readWitnessPow $g⟩)

theorem reachesP1A : Admits p1APrior p1AContext := by
  witnessPoint reachesPrivate (NatWitnessCharThms.p1WitnessStep (by readProof1 privContext))
theorem reachesP1 : Admits p1Prior p1Context := by
  witnessPoint reachesP1A (NatWitnessCharThms.p1ThmStep (G := p1AContext) (by readProof1 p1AContext) (.inr ⟨rfl,rfl,rfl⟩))

private theorem uintCtorTy : StringWitnessUIntPrefix.u32Context.1.constType 325 0 NatWitnessUInt32.ctorType 0 :=
  StringWitnessUIntPrefix.u32Slots.ctor
private theorem bvBoundTy : StringWitnessUIntPrefix.ofNatLTContext.1.constType 329 0 NatWitnessBitVecOps.ofNatLTType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem p1Ty : p1Context.1.constType 351 0 NatWitnessCharOfNat.proof1Type 0 :=
  .inr ⟨rfl,rfl,rfl⟩

local macro "readProof2" g:term : tactic => `(tactic| (
  have a : andContext.1.constType 334 0 NatWitnessAnd.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have o : orContext.1.constType 337 0 NatWitnessOr.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  exact ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,by witnessNatSupport $g,
    by keepWitnessRead,by keepWitnessRead,by have := uintCtorTy; keepWitnessRead,
    by have := bvBoundTy; keepWitnessRead,by have := p1Ty; keepWitnessRead,by have := readU32Nat; keepWitnessRead⟩))

theorem reachesP2A : Admits p2APrior p2AContext := by
  witnessPoint reachesP1 (NatWitnessCharThms.p2WitnessStep (by readProof2 p1Context))
theorem reachesP2 : Admits p2Prior p2Context := by
  witnessPoint reachesP2A (NatWitnessCharThms.p2ThmStep (G := p2AContext) (by readProof2 p2AContext) (.inr ⟨rfl,rfl,rfl⟩))

theorem exactPrefix :
    canonical p2Prior 343 = some NatWitnessDecInst.And.instPoint.name ∧
    canonical p2Prior 346 = some NatWitnessDecInst.Or.instPoint.name ∧
    canonical p2Prior 349 = some privPoint.name ∧
    canonical p2Prior 351 = some p1Thm.name ∧
    canonical p2Prior 353 = some p2Thm.name := by decide

end VLean.TermAdmission.StringWitnessCharTheoremPrefix
