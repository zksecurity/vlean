/- Complete admitted histories for division, modulus and right shift. The
   only replacement terms are proofs of theorem declarations, whose
   circuit identity binds the statement but not its proof. -/
import Proof.TermAdmission.NatShiftRightWitness
import Proof.TermAdmission.NatAddOneUnfold

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatCertificateWitnesses
open Core Core.Admission Core.Families Core.Primitive
open NatDivisionWitness

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

private theorem matchColumns : NaturalLiteral.NatColumns NatDivMatcherPrefix.matchContext.1 :=
  ⟨rfl,matchNat.former,rfl,matchNat.zero,rfl,matchNat.succ⟩

private theorem matchRec : NatAddGo.RecFacts NatDivMatcherPrefix.matchContext :=
  NatDivMatcherPrefix.recFacts.point NatDivMatch.matchPoint (by decide) (by decide)

private theorem matchZero : NatAddGo.ZeroFacts NatDivMatcherPrefix.matchContext :=
  NatDivMatcherPrefix.zeroFacts.point NatDivMatch.matchPoint (by decide) (by decide)

private theorem unfolding : NatAddOne.Slots NatDivMatcherPrefix.matchContext := by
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
  exact ⟨matchColumns,matchNumeral,matchRec,matchZero,pprodReads,rfl,
    by keepRead,by keepRead,
    ⟨rfl,rfl,by keepRead,by keepRead⟩,⟨rfl,rfl,by keepRead,by keepRead⟩,
    ⟨rfl,rfl,by keepRead,by keepRead⟩,⟨rfl,rfl,by keepRead,by keepRead⟩,
    ⟨rfl,rfl,by keepRead,by keepRead⟩⟩

theorem addOne : MatchSuccAdd := NatAddOne.addOne unfolding
theorem heq : NatDivMatcherPrefix.HEqStep := NatWitnessHEq.familyStep _ _ _

theorem divAdmitted : Admits divPrior divContext := reachesDiv heq addOne
theorem modAdmitted : Admits modPrior modContext := reachesMod heq addOne
theorem shiftAdmitted : Admits NatShiftRightWitness.prior NatShiftRightWitness.context :=
  NatShiftRightWitness.reaches heq addOne

theorem divWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 0) :=
  ⟨_,⟨divPrior,divAdmitted⟩,NatDivPoint.point,.head _,rfl,divAuthenticated,rfl,divCovered,divOutside,
    NatDivPoint.divOne _,NatDivPoint.divZero _⟩

theorem modWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natModName ∧
      canonical h.declarations p.index = some ConLeche.natModName ∧
      Γ.1.natOpClass p.index = 5 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 0) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 1) :=
  ⟨_,⟨modPrior,modAdmitted⟩,NatModuloPoint.point,.head _,rfl,modAuthenticated,rfl,modCovered,modOutside,
    NatModuloPoint.modOne _,NatModuloPoint.modZero _⟩

theorem shiftWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftRightName ∧
      canonical h.declarations p.index = some ConLeche.natShiftRightName ∧
      Γ.1.natOpClass p.index = 14 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) :=
  ⟨_,⟨NatShiftRightWitness.prior,shiftAdmitted⟩,NatShiftRightWitness.point,.head _,rfl,
    NatShiftRightWitness.authenticated,rfl,NatShiftRightWitness.covered,NatShiftRightWitness.outside,
    NatShiftRightWitness.reduces⟩

end VLean.TermAdmission.NatCertificateWitnesses
