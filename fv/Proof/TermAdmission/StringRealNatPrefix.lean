/- A common exact arithmetic prefix for the character and string export.
   Multiplication reads the addition slot of the division witness. -/
import Proof.TermAdmission.NatModuloRealClasses
import Proof.TermAdmission.NatPowWitness
import Proof.TermAdmission.PointStepLift

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringRealNatPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatModuloRealClasses.Div (hinstPrior hinstContext reachesHInst)

private theorem numeralTyped {G : Context} (s : NatWitnessOfNat.NumeralSlots G)
    (addr : G.1.natAddress 0 = true) (low : G.1.natCtorAddress 1 = some false)
    (high : G.1.natCtorAddress 2 = some true)
    (n : Nat) (bounded : natBounded n) : Core.Check G.1 G.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped s bounded addr
    ⟨⟨1,0,_,low,s.basis.nat.zero⟩,⟨2,0,_,high,s.basis.nat.succ⟩⟩


scoped macro "keepWitnessRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

scoped macro "readWitnessNat" : tactic => `(tactic|
  (let raw := NatAddWitnessCases.natSlotsBefore
   exact ⟨by have := raw.former; keepWitnessRead,by have := raw.zero; keepWitnessRead,
     by have := raw.succ; keepWitnessRead,by have := raw.recursor; keepWitnessRead⟩))

scoped macro "readWitnessNumerals" : tactic => `(tactic|
  (let s := NatPredWitness.numeralSlots
   exact ⟨⟨by readWitnessNat,by have := s.basis.data; keepWitnessRead,by have := s.basis.parent; keepWitnessRead,
       by have := s.basis.fields; keepWitnessRead,rfl,by have := s.basis.former; keepWitnessRead,
       by have := s.basis.ctor; keepWitnessRead⟩,
     by have := s.projTypeAt; keepWitnessRead,by have := s.instTypeAt; keepWitnessRead,
     by have := s.projValueAt; keepWitnessRead,by have := s.instValueAt; keepWitnessRead,rfl,rfl,rfl,rfl⟩))

private theorem casesTy : NatAddWitness.casesContext.1.constType 11 1 NatAddWitnessCases.casesType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem brecTy : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem unitTy : NatPredWitness.unitContext.1.constType 22 0 (.sort L) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem unitValueTy : NatPredWitness.unitCtorContext.1.constType 23 0 (.const 22 []) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem predMatchTy : NatPredWitness.matchContext'.1.constType 36 1 NatPredMatch.matchType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem matchMulTy : NatSubWitness.mulContext.1.constType 40 1 NatMulMatch.matchType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem addTy : NatDivAddPrefix.addContext.1.constType 50 0 NatAddPoint.addType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

local macro "readRec" : tactic => `(tactic|
  (let r := NatAddWitness.matchRecFacts
   exact ⟨by readWitnessNat,rfl,rfl,rfl,rfl,rfl,rfl,by have := r.recData; keepWitnessRead,
     by have := r.recItem; keepWitnessRead,by have := r.ctorOf; keepWitnessRead,
     by have := r.ctorData; keepWitnessRead,rfl,rfl⟩))

local macro "readBelow" : tactic => `(tactic|
  (let b := NatAddWitness.matchBelowFacts
   exact ⟨by have := b.declared; keepWitnessRead,by have := b.value; keepWitnessRead,rfl,rfl⟩))

local macro "readAddHelper" : tactic => `(tactic|
  (let p := NatAddWitness.helperSlots
   let b := NatAddWitness.matchBelowFacts
   have m : NatAddWitness.matchContext.1.constType 12 1 NatAddWitnessCases.MatchOne.matchType 0 :=
     .inr ⟨rfl,rfl,rfl⟩
   exact ⟨by readWitnessNat,by have := b.declared; keepWitnessRead,by keepWitnessRead,
     by have := p.prodTy; keepWitnessRead,by have := p.mkTy; keepWitnessRead,rfl,
     by have := p.parent; keepWitnessRead,by have := p.fields; keepWitnessRead,
     by have := p.ind; keepWitnessRead⟩))

def mulHelper := NatMulHelper.pointAt 40 50
abbrev mulHelperPrior := .point mulHelper :: hinstPrior
abbrev mulHelperContext := publishPoint hinstContext mulHelper
abbrev mulPrior := .point NatMulWitness.mulPoint :: mulHelperPrior
abbrev mulContext := publishPoint mulHelperContext NatMulWitness.mulPoint
abbrev powHelperPrior := .point NatPowHelper.point :: mulPrior
abbrev powHelperContext := publishPoint mulContext NatPowHelper.point
abbrev powPrior := .point NatPowPoint.point :: powHelperPrior
abbrev powContext := publishPoint powHelperContext NatPowPoint.point

theorem reachesMulHelper : Admits mulHelperPrior mulHelperContext := by
  let r := reachesHInst
  have num : NatWitnessOfNat.NumeralSlots hinstContext := by readWitnessNumerals
  have slots : NatMulHelper.SlotsAt hinstContext 40 50 :=
    ⟨by readAddHelper,by have := matchMulTy; keepWitnessRead,by have := addTy; keepWitnessRead,
      numeralTyped num rfl rfl rfl 0 (by unfold natBounded; decide)⟩
  have red := NatAddWitness.helperBelowSucc (G := hinstContext) (by readRec) (by readBelow)
  refine .point r (freshName (by decide)) (.admit (freshIndex r (by decide)) (fun _ => by decide)
    ⟨rfl,rfl,by decide⟩ L (NatAddHelper.formed slots.basis) ?_ (fun _ h => nomatch h))
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatMulHelper.checkedBodyAt slots red,.inl rfl⟩

theorem reachesMul : Admits mulPrior mulContext := by
  let r := reachesMulHelper
  have nat : NatAddWitnessCases.NatSlots mulHelperContext := by readWitnessNat
  refine .point r (freshName (by decide)) (.admit (freshIndex r (by decide)) (fun _ => by decide)
    ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed nat) ?_ (fun _ h => nomatch h))
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddPoint.checkedBinaryBrec nat
    (by have := brecTy; keepWitnessRead) (.inr ⟨rfl,rfl,rfl⟩),.inl rfl⟩

private theorem powSlots : NatPowHelper.Slots mulContext := by
  have n : NatAddWitnessCases.NatSlots mulContext := by readWitnessNat
  have p : NatAddHelper.Slots mulContext := by readAddHelper
  refine ⟨⟨n,⟨by have := unitTy; keepWitnessRead,by have := unitValueTy; keepWitnessRead⟩,
    by readWitnessNumerals,by have := casesTy; keepWitnessRead,rfl,rfl,rfl,rfl⟩,
    p.belowTy,by have := predMatchTy; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,p.prodTy,p.mkTy,
    rfl,p.parent,p.fields,p.ind⟩

theorem reachesPowHelper : Admits powHelperPrior powHelperContext := by
  let r := reachesMul
  have bs : NatAddGo.BelowFacts mulContext := by readBelow
  have rs : NatAddGo.RecFacts mulContext := by readRec
  have below : NatPowHelper.BelowSuccAt mulContext :=
    ⟨NatAddGo.residualAt L L NatPowHelper.motive NatPowHelper.predecessor,rfl,
      NatAddGo.belowSuccFvar bs rs L L NatAddWitness.belowLevelOne (p := NatPowHelper.motive) rfl 1 N⟩
  exact .point r (freshName (by decide))
    (PointStep.dispatch (NatPowHelper.step powSlots below (freshIndex r (by decide))))

theorem reachesPow : Admits powPrior powContext := by
  let r := reachesPowHelper
  exact .point r (freshName (by decide)) (PointStep.dispatch (NatPowPoint.step (by readWitnessNat)
    (by have := brecTy; keepWitnessRead) (.inr ⟨rfl,rfl,rfl⟩)
    (by decide) (freshIndex r (by decide))))

theorem mulPowNames : canonical powPrior 35 = some ConLeche.natMulName ∧
    canonical powPrior 44 = some ConLeche.natPowName := by decide

end VLean.TermAdmission.StringRealNatPrefix
