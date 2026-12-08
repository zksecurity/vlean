/- Assemble the three outer declaration steps from the authenticated matcher
   prefix. The slot certificates are read from this concrete history. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatDivisionMatcherPrefix
import Proof.TermAdmission.NatDivisionHelper
import Proof.TermAdmission.NatAddClassReduction
import Proof.TermAdmission.NatModuloPoint
import Proof.ArithmeticCertificate.Coverage

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivisionWitness
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L S)
open Core.Recursive (baseFull)
open Core.Primitive (app₂)
open NatAddWitness (freshIndex freshName)
open NatDivMatcherPrefix (matchContext matchPrior HEqStep reachesMatch)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev helperPrior := .point NatDivHelper.point :: matchPrior
abbrev helperContext := publishPoint matchContext NatDivHelper.point
abbrev goPrior := .point NatDivGo.point :: helperPrior
abbrev goContext := publishPoint helperContext NatDivGo.point
abbrev divPrior := .point NatDivPoint.point :: goPrior
abbrev divContext := publishPoint goContext NatDivPoint.point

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

theorem numeralTyped {G : Context} (s : NatWitnessOfNat.NumeralSlots G)
    (addr : G.1.natAddress 0 = true) (low : G.1.natCtorAddress 1 = some false)
    (high : G.1.natCtorAddress 2 = some true)
    (n : Nat) (bounded : natBounded n) : Core.Check G.1 G.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped s bounded addr
    ⟨⟨1,0,_,low,s.basis.nat.zero⟩,⟨2,0,_,high,s.basis.nat.succ⟩⟩

theorem matchNat : NatAddWitnessCases.NatSlots matchContext :=
  NatDivMatcherPrefix.nat.point NatDivMatch.matchPoint

theorem matchNumeral : NatWitnessOfNat.NumeralSlots matchContext := by numeralReads matchNat

open NatDivClassPrefix in
theorem matchAdd : NatAddClassReduction.Reads matchContext := by
  let a : NatWitnessAdd.Slots addContext := NatWitnessAdd.publishedSlots _ _
  let h : NatWitnessHAdd.Slots haddContext := NatWitnessHAdd.publishedSlots _ _
  have p : addProjContext.1.constType 95 1 NatWitnessAdd.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have pv : addProjContext.1.constValue 95 NatWitnessAdd.projValue 0 := .inr ⟨rfl,rfl⟩
  have i : addInstContext.1.constType 96 0 NatWitnessAdd.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have iv : addInstContext.1.constValue 96 (NatWitnessAdd.instValue 50) 0 := .inr ⟨rfl,rfl⟩
  have hp : haddProjContext.1.constType 100 3 NatWitnessHAdd.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hpv : haddProjContext.1.constValue 100 NatWitnessHAdd.projValue 0 := .inr ⟨rfl,rfl⟩
  have hi : haddInstContext.1.constType 101 1 NatWitnessHAdd.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hiv : haddInstContext.1.constValue 101 NatWitnessHAdd.instValue 0 := .inr ⟨rfl,rfl⟩
  exact ⟨⟨by have := a.data; keepRead,by have := a.parent; keepRead,by have := a.fields; keepRead,
      rfl,by have := a.former; keepRead,by have := a.ctor; keepRead⟩,
    ⟨by have := h.data; keepRead,by have := h.parent; keepRead,by have := h.fields; keepRead,
      rfl,by have := h.former; keepRead,by have := h.ctor; keepRead⟩,
    by keepRead,by keepRead,by keepRead,by keepRead,by keepRead,by keepRead,by keepRead,by keepRead,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open NatDivClassPrefix in
theorem matchFuel : NatDivFuel.Slots matchContext := by
  let os := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
  have out : NatWitnessOutParam.Slots matchContext :=
    ⟨by have := os.type; keepRead,by have := os.value; keepRead,rfl,rfl⟩
  have p : hsubProjContext.1.constType 110 3 NatWitnessHSub.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hi : hsubInstContext.1.constType 111 1 NatWitnessHSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have i : subInstContext.1.constType 106 0 NatWitnessSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨matchNat,by orderReads,
    numeralTyped matchNumeral rfl rfl rfl 0 (by unfold natBounded; decide),
    numeralTyped matchNumeral rfl rfl rfl 1 NaturalLiteral.boundedOne,
    NatDivTheoremPrefix.typedAddAt matchAdd.hProjType matchAdd.hInstType matchAdd.instType out,
    NatDivTheoremPrefix.typedSubAt (by keepRead) (by keepRead) (by keepRead) out⟩

theorem pprodReads : WitnessPProd.Slots matchContext := by
  let g := NatAddWitness.pprodContext
  let e := NatAddWitness.PProdBlock.member
  let c := NatAddWitness.PProdBlock.ctor
  have pf : g.1.constType 7 2 StructuralShape.pprodFormer 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have pc : g.1.constType 8 2 (StructuralShape.pprodCtor 7) 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  have pa : g.2.ctorOf 8 7 0 := .inr ⟨e,.head _,c,rfl,rfl,rfl⟩
  have pn : g.2.ctorData 8 2 2 0 := .inr ⟨e,.head _,c,.head _,rfl,rfl,rfl⟩
  have pi : g.2.indData 7 2 0 1 0 := .inr ⟨e,.head _,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by keepRead,by keepRead,rfl,by keepRead,by keepRead,by keepRead⟩

theorem matchBelow : NatAddGo.BelowFacts matchContext := by
  let s := NatAddGo.BelowFacts.of_point NatAddWitness.pprodContext
  exact ⟨by have := s.declared; keepRead,by have := s.value; keepRead,rfl,rfl⟩

private theorem matchCond : matchContext.1.constType 166 1 (DiteWitness.diteType 155) 0 := by
  have : NatDivPrefix.diteContext.1.constType 166 1 (DiteWitness.diteType 155) 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem matchNot : matchContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 := by
  have : NatDivPrefix.notContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem matchBrec : matchContext.1.constType 14 1 NatAddBrecOn.brecType 0 := by
  have : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead

theorem matchSuccAdd
    (plain : ∀ i, Core.DefEq matchContext.1 matchContext.2
      (.app S (.fvar i N)) (app₂ 50 (.fvar i N) NatDivFuel.oneTerm) true)
    (i : Nat) : Core.DefEq matchContext.1 matchContext.2
      (.app S (.fvar i N)) (NatDivFuel.add (.fvar i N) NatDivFuel.oneTerm) true := by
  have red := NatAddClassReduction.reduces matchAdd (a := .fvar i N) (b := NatDivFuel.oneTerm) rfl rfl
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true red
      (fun _ => baseFull (.defeq_symm _ _ true true (plain i) ⟨rfl,rfl,.inr rfl⟩))
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

def MatchSuccAdd : Prop := ∀ i : Nat, Core.DefEq matchContext.1 matchContext.2
  (.app S (.fvar i N)) (app₂ 50 (.fvar i N) NatDivFuel.oneTerm) true

theorem helperReads (add : MatchSuccAdd) : NatDivHelper.Slots matchContext := by
  have fuel : matchContext.1.constType 189 0 NatDivFuel.declType 0 :=
    .inl (.inl (.inr ⟨rfl,rfl,rfl⟩))
  exact ⟨matchFuel,matchBelow,NatDivMatcherPrefix.recFacts.point NatDivMatch.matchPoint (by decide) (by decide),
    pprodReads,.inr ⟨rfl,rfl,rfl⟩,fuel,matchCond,matchNot,matchSuccAdd add⟩

theorem reachesHelper (cert : HEqStep) (add : MatchSuccAdd) : Admits helperPrior helperContext := by
  have r := reachesMatch cert
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivHelper.step (helperReads add)
    (freshIndex r (by decide))
    (fun h => ((by decide : NatDivHelper.point.name ∉ Reserved.protectedNames) h).elim)))

private theorem helperNat : NatAddWitnessCases.NatSlots helperContext :=
  matchNat.point NatDivHelper.point

theorem reachesGo (cert : HEqStep) (add : MatchSuccAdd) : Admits goPrior goContext := by
  have r := reachesHelper cert add
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivGo.step (bl := 21)
    ⟨helperNat,by orderReads,numeralTyped (by numeralReads helperNat) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inr ⟨rfl,rfl,rfl⟩,.inl matchBrec⟩ (freshIndex r (by decide))
    (fun h => ((by decide : NatDivGo.point.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesDiv (cert : HEqStep) (add : MatchSuccAdd) : Admits divPrior divContext := by
  have r := reachesGo cert add
  have n := helperNat.point NatDivGo.point
  have succ : NatDivTheoremPrefix.ltContext.1.constType 188 0 NatDivPoint.ltSuccType 0 := .inr ⟨rfl,rfl,rfl⟩
  have decideLt : NatDivDeciderPrefix.decLtContext.1.constType 178 0 NatDec.decLtType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivPoint.step (prior := goPrior) (bl := 21)
    ⟨n,by orderReads,numeralTyped (by numeralReads n) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inl (.inl matchCond),.inl (.inl matchNot),.inr ⟨rfl,rfl,rfl⟩,by keepRead,by keepRead⟩
    (freshIndex r (by decide)) (by decide)))

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

theorem divCovered : ∀ d ∈ divPrior, ArithmeticCovered d := by decide
theorem divOutside : ¬ Covered (.point NatDivPoint.point) := by decide
theorem divAuthenticated : canonical divPrior 187 = some ConLeche.natDivName := by decide

/- The modulus history shares the matcher prefix with division, but does
   not need to publish the Nat.div point. -/
abbrev modHelperPrior := .point NatDivHelper.modPoint :: matchPrior
abbrev modHelperContext := publishPoint matchContext NatDivHelper.modPoint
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

theorem reachesModHelper (cert : HEqStep) (add : MatchSuccAdd) : Admits modHelperPrior modHelperContext := by
  have r := reachesMatch cert
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivHelper.modStep (helperReads add)
    (freshIndex r (by decide))
    (fun h => ((by decide : NatDivHelper.modPoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem modHelperNat : NatAddWitnessCases.NatSlots modHelperContext := matchNat.point NatDivHelper.modPoint

theorem reachesModGo (cert : HEqStep) (add : MatchSuccAdd) : Admits modGoPrior modGoContext := by
  have r := reachesModHelper cert add
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivGo.modStep (bl := 21)
    ⟨modHelperNat,by orderReads,numeralTyped (by numeralReads modHelperNat) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inr ⟨rfl,rfl,rfl⟩,.inl matchBrec⟩ (freshIndex r (by decide))
    (fun h => ((by decide : NatDivGo.modPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesModCore (cert : HEqStep) (add : MatchSuccAdd) : Admits modCorePrior modCoreContext := by
  have r := reachesModGo cert add
  have n := modHelperNat.point NatDivGo.modPoint
  have succ : NatDivTheoremPrefix.ltContext.1.constType 188 0 NatDivPoint.ltSuccType 0 := .inr ⟨rfl,rfl,rfl⟩
  have decLt : NatDivDeciderPrefix.decLtContext.1.constType 178 0 NatDec.decLtType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatDivPoint.modCoreStep (bl := 21)
    ⟨n,by orderReads,numeralTyped (by numeralReads n) rfl rfl rfl 0 (by unfold natBounded; decide),
      .inl (.inl matchCond),.inl (.inl matchNot),.inr ⟨rfl,rfl,rfl⟩,by keepRead,by keepRead⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatDivPoint.modCore.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesIte (cert : HEqStep) (add : MatchSuccAdd) : Admits itePrior iteContext := by
  have r := reachesModCore cert add
  have h := NatDivTheoremPrefix.fuelSupportAt.order.dec.decF
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloBranch.iteStep
    ⟨by keepRead,by have := matchNot; keepRead,by have := matchCond; keepRead⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloBranch.itePoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem eqType : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem eqRefl : NatDivTheoremPrefix.eqContext.1.constType 171 1 (NatDivMatch.eqReflAt (.param 0)) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

theorem reachesNamed (cert : HEqStep) (add : MatchSuccAdd) : Admits namedPrior namedContext := by
  have r := reachesIte cert add
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloNamedPattern.step
    (by have := eqType; keepRead) (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloNamedPattern.point.name ∉ Reserved.protectedNames) h).elim)))

private theorem namedRec : NatAddGo.RecFacts namedContext := by
  let r := NatDivMatcherPrefix.recFacts
  apply r.point NatDivMatch.matchPoint (by decide) (by decide)
    |>.point NatDivHelper.modPoint (by decide) (by decide)
    |>.point NatDivGo.modPoint (by decide) (by decide)
    |>.point NatDivPoint.modCore (by decide) (by decide)
    |>.point NatModuloBranch.itePoint (by decide) (by decide)
    |>.point NatModuloNamedPattern.point (by decide) (by decide)

theorem reachesModMatch (cert : HEqStep) (add : MatchSuccAdd) : Admits modMatchPrior modMatchContext := by
  have r := reachesNamed cert add
  have caseTy := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
  have num : NatWitnessOfNat.NumeralSlots namedContext := by numeralReads namedRec.nat
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloMatch.step
    ⟨namedRec.nat,namedRec,num,numeralTyped num rfl rfl rfl 0 (by unfold natBounded; decide),
      by have := eqType; keepRead,by have := eqRefl; keepRead,by keepRead,
      ⟨.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    (freshIndex r (by decide))
    (fun h => ((by decide : NatModuloMatch.point.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesMod (cert : HEqStep) (add : MatchSuccAdd) : Admits modPrior modContext := by
  have r := reachesModMatch cert add
  have n := namedRec.nat.point NatModuloMatch.point
  have ite : iteContext.1.constType 132 1 NatModuloBranch.iteType 0 := .inr ⟨rfl,rfl,rfl⟩
  have core : modCoreContext.1.constType 136 0 NatDivPoint.divType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatModuloPoint.step (prior := modMatchPrior)
    ⟨n,by orderReads,numeralTyped (by numeralReads n) rfl rfl rfl 0 (by unfold natBounded; decide),
      by have := eqType; keepRead,by keepRead,by keepRead,.inr ⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    (freshIndex r (by decide)) (by decide)))

theorem modCovered : ∀ d ∈ modPrior, ArithmeticCovered d := by decide
theorem modOutside : ¬ Covered (.point NatModuloPoint.point) := by decide
theorem modAuthenticated : canonical modPrior 138 = some ConLeche.natModName := by decide

end VLean.TermAdmission.NatDivisionWitness
