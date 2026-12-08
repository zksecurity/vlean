/- A common admitted history containing both division and modulus.
   Later certificate-backed operations use both exported definitions. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatCertificateWitnesses

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivisionModPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L S)
open Core.Recursive (baseFull)
open Core.Primitive (app₂)
open NatAddWitness (freshIndex freshName)
open NatDivisionWitness (divContext divPrior matchNat pprodReads numeralTyped)
open NatCertificateWitnesses (divAdmitted)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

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

private theorem divNat : NatAddWitnessCases.NatSlots divContext :=
  matchNat.point NatDivHelper.point |>.point NatDivGo.point |>.point NatDivPoint.point

private theorem divNumeral : NatWitnessOfNat.NumeralSlots divContext := by numeralReads divNat

private theorem divRec : NatAddGo.RecFacts divContext := by
  let r := NatDivMatcherPrefix.recFacts
  apply r.point NatDivMatch.matchPoint (by decide) (by decide)
    |>.point NatDivHelper.point (by decide) (by decide)
    |>.point NatDivGo.point (by decide) (by decide)
    |>.point NatDivPoint.point (by decide) (by decide)

private theorem divZero : NatAddGo.ZeroFacts divContext := by
  let r := NatDivMatcherPrefix.zeroFacts
  apply r.point NatDivMatch.matchPoint (by decide) (by decide)
    |>.point NatDivHelper.point (by decide) (by decide)
    |>.point NatDivGo.point (by decide) (by decide)
    |>.point NatDivPoint.point (by decide) (by decide)

private theorem divPProd : WitnessPProd.Slots divContext :=
  ⟨.inl (.inl (.inl pprodReads.prodTy)),.inl (.inl (.inl pprodReads.mkTy)),
    rfl,pprodReads.parent,pprodReads.fields,pprodReads.ind⟩

private theorem divReads : NatAddOne.Slots divContext := by
  let G := NatDivAddPrefix.addContext
  have addV : G.1.constValue 50 (NatAddPoint.binaryBrecValue 49) 0 := .inr ⟨rfl,rfl⟩
  have addT : G.1.constType 50 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have fV : G.1.constValue 49 NatAddHelper.helperValue 0 := .inl (.inr ⟨rfl,rfl⟩)
  have fT : G.1.constType 49 0 NatAddPoint.helperType 0 := .inl (.inr ⟨rfl,rfl,rfl⟩)
  have bV : NatAddWitness.brecContext.1.constValue 14 NatAddBrecOn.brecVal 0 := .inr ⟨rfl,rfl⟩
  have bT : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩
  have gV : NatAddWitness.goContext.1.constValue 13 NatAddGo.goValue 0 := .inr ⟨rfl,rfl⟩
  have gT : NatAddWitness.goContext.1.constType 13 1 NatAddGo.goType 0 := .inr ⟨rfl,rfl,rfl⟩
  have mV : NatAddWitness.matchContext.1.constValue 12 NatAddWitnessCases.MatchOne.matchValue 0 := .inr ⟨rfl,rfl⟩
  have mT : NatAddWitness.matchContext.1.constType 12 1 NatAddWitnessCases.MatchOne.matchType 0 := .inr ⟨rfl,rfl,rfl⟩
  have cV : NatAddWitness.casesContext.1.constValue 11 NatAddWitnessCases.casesValue 0 := .inr ⟨rfl,rfl⟩
  have cT : NatAddWitness.casesContext.1.constType 11 1 NatAddWitnessCases.casesType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨⟨rfl,divNat.former,rfl,divNat.zero,rfl,divNat.succ⟩,divNumeral,divRec,divZero,divPProd,rfl,
    by keepRead,by keepRead,
    ⟨rfl,rfl,by keepRead,by keepRead⟩,⟨rfl,rfl,by keepRead,by keepRead⟩,
    ⟨rfl,rfl,by keepRead,by keepRead⟩,⟨rfl,rfl,by keepRead,by keepRead⟩,
    ⟨rfl,rfl,by keepRead,by keepRead⟩⟩

private theorem divAdd : NatAddClassReduction.Reads divContext := by
  let r := NatDivisionWitness.matchAdd
  exact ⟨r.add.point (by decide) |>.point (by decide) |>.point (by decide),
    r.hAdd.point (by decide) |>.point (by decide) |>.point (by decide),
    by have := r.projType; keepRead,by have := r.projValue; keepRead,
    by have := r.instType; keepRead,by have := r.instValue; keepRead,
    by have := r.hProjType; keepRead,by have := r.hProjValue; keepRead,
    by have := r.hInstType; keepRead,by have := r.hInstValue; keepRead,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem divSuccAdd (i : Nat) : Core.DefEq divContext.1 divContext.2
    (.app S (.fvar i N)) (NatDivFuel.add (.fvar i N) NatDivFuel.oneTerm) true := by
  have red := NatAddClassReduction.reduces divAdd (a := .fvar i N) (b := NatDivFuel.oneTerm) rfl rfl
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true red
      (fun _ => baseFull (.defeq_symm _ _ true true (NatAddOne.addOne divReads i) ⟨rfl,rfl,.inr rfl⟩))
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

open NatDivClassPrefix in
private theorem divFuel : NatDivFuel.Slots divContext := by
  let os := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
  have out : NatWitnessOutParam.Slots divContext :=
    ⟨by have := os.type; keepRead,by have := os.value; keepRead,rfl,rfl⟩
  have p : hsubProjContext.1.constType 110 3 NatWitnessHSub.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hi : hsubInstContext.1.constType 111 1 NatWitnessHSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have i : subInstContext.1.constType 106 0 NatWitnessSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨divNat,by orderReads,
    numeralTyped divNumeral rfl rfl rfl 0 (by unfold natBounded; decide),
    numeralTyped divNumeral rfl rfl rfl 1 NaturalLiteral.boundedOne,
    NatDivTheoremPrefix.typedAddAt divAdd.hProjType divAdd.hInstType divAdd.instType out,
    NatDivTheoremPrefix.typedSubAt (by keepRead) (by keepRead) (by keepRead) out⟩

private theorem matchCond : divContext.1.constType 166 1 (DiteWitness.diteType 155) 0 := by
  have : NatDivPrefix.diteContext.1.constType 166 1 (DiteWitness.diteType 155) 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem matchNot : divContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 := by
  have : NatDivPrefix.notContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem matchBrec : divContext.1.constType 14 1 NatAddBrecOn.brecType 0 := by
  have : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead

private theorem modHelperReads : NatDivHelper.Slots divContext := by
  have fuel : NatDivTheoremPrefix.fuelContext.1.constType 189 0 NatDivFuel.declType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have matcher : NatDivMatcherPrefix.matchContext.1.constType 184 1 NatDivMatch.matchType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have b := NatDivisionWitness.matchBelow
  exact ⟨divFuel,b.point _ (by decide) |>.point _ (by decide) |>.point _ (by decide),
    divRec,divPProd,by keepRead,by keepRead,matchCond,matchNot,divSuccAdd⟩

abbrev modHelperPrior := .point NatDivHelper.modPoint :: divPrior
abbrev modHelperContext := publishPoint divContext NatDivHelper.modPoint
abbrev modGoPrior := .point NatDivGo.modPoint :: modHelperPrior
abbrev modGoContext := publishPoint modHelperContext NatDivGo.modPoint
abbrev modCorePrior := .point NatDivPoint.modCore :: modGoPrior
abbrev modCoreContext := publishPoint modGoContext NatDivPoint.modCore
abbrev itePrior := .point NatModuloBranch.itePoint :: modCorePrior
abbrev iteContext := publishPoint modCoreContext NatModuloBranch.itePoint
abbrev namedPrior := .point NatModuloNamedPattern.point :: itePrior
abbrev namedContext := publishPoint iteContext NatModuloNamedPattern.point
abbrev modMatchPrior := .point NatModuloMatch.point :: namedPrior
abbrev modMatchContext := publishPoint namedContext NatModuloMatch.point
abbrev modPrior := .point NatModuloPoint.point :: modMatchPrior
abbrev modContext := publishPoint modMatchContext NatModuloPoint.point

theorem reachesModHelper : Admits modHelperPrior modHelperContext := by
  have r := divAdmitted
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivHelper.modStep modHelperReads
    (freshIndex r (by decide))
    (fun h => ((by decide : NatDivHelper.modPoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem modHelperNat : NatAddWitnessCases.NatSlots modHelperContext := divNat.point NatDivHelper.modPoint

theorem reachesModGo : Admits modGoPrior modGoContext := by
  have r := reachesModHelper
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivGo.modStep (bl := 21)
    ⟨modHelperNat,by orderReads,numeralTyped (by numeralReads modHelperNat) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inr ⟨rfl,rfl,rfl⟩,.inl matchBrec⟩ (freshIndex r (by decide))
    (fun h => ((by decide : NatDivGo.modPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesModCore : Admits modCorePrior modCoreContext := by
  have r := reachesModGo
  have n := modHelperNat.point NatDivGo.modPoint
  have succ : NatDivTheoremPrefix.ltContext.1.constType 188 0 NatDivPoint.ltSuccType 0 := .inr ⟨rfl,rfl,rfl⟩
  have decLt : NatDivDeciderPrefix.decLtContext.1.constType 178 0 NatDec.decLtType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivPoint.modCoreStep (bl := 21)
    ⟨n,by orderReads,numeralTyped (by numeralReads n) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inl (.inl matchCond),.inl (.inl matchNot),.inr ⟨rfl,rfl,rfl⟩,by keepRead,by keepRead⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatDivPoint.modCore.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesIte : Admits itePrior iteContext := by
  have r := reachesModCore
  have h := NatDivTheoremPrefix.fuelSupportAt.order.dec.decF
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloBranch.iteStep
    ⟨by keepRead,by have := matchNot; keepRead,by have := matchCond; keepRead⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloBranch.itePoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem eqType : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem eqRefl : NatDivTheoremPrefix.eqContext.1.constType 171 1 (NatDivMatch.eqReflAt (.param 0)) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

theorem reachesNamed : Admits namedPrior namedContext := by
  have r := reachesIte
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloNamedPattern.step
    (by have := eqType; keepRead) (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloNamedPattern.point.name ∉ Reserved.protectedNames) h).elim)))

private theorem namedRec : NatAddGo.RecFacts namedContext := by
  let r := divReads.recf
  apply r.point NatDivHelper.modPoint (by decide) (by decide)
    |>.point NatDivGo.modPoint (by decide) (by decide)
    |>.point NatDivPoint.modCore (by decide) (by decide)
    |>.point NatModuloBranch.itePoint (by decide) (by decide)
    |>.point NatModuloNamedPattern.point (by decide) (by decide)

theorem reachesModMatch : Admits modMatchPrior modMatchContext := by
  have r := reachesNamed
  have caseTy := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
  have num : NatWitnessOfNat.NumeralSlots namedContext := by numeralReads namedRec.nat
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloMatch.step
    ⟨namedRec.nat,namedRec,num,numeralTyped num rfl rfl rfl 0 (by unfold natBounded; decide),
      by have := eqType; keepRead,by have := eqRefl; keepRead,by keepRead,
      ⟨.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloMatch.point.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesMod : Admits modPrior modContext := by
  have r := reachesModMatch
  have n := namedRec.nat.point NatModuloMatch.point
  have ite : iteContext.1.constType 132 1 NatModuloBranch.iteType 0 := .inr ⟨rfl,rfl,rfl⟩
  have core : modCoreContext.1.constType 136 0 NatDivPoint.divType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloPoint.step (prior := modMatchPrior)
    ⟨n,by orderReads,numeralTyped (by numeralReads n) rfl rfl rfl 0 (by unfold natBounded; decide),
      by have := eqType; keepRead,by keepRead,by keepRead,.inr ⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    (freshIndex r (by decide)) (by decide)))

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

theorem covered : ∀ d ∈ modPrior, ArithmeticCovered d := by decide
theorem authenticated :
    canonical modPrior 187 = some ConLeche.natDivName ∧
    canonical modPrior 138 = some ConLeche.natModName := by decide

end VLean.TermAdmission.NatDivisionModPrefix
