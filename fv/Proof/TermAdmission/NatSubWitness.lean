/- Assembly of an admitted Nat.sub history and literal subtractions. It extends the Nat.pred
history with Nat.mul.match_1 at 40, Nat.sub._f at 38 and Nat.sub at 39. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatPredWitness
import Proof.TermAdmission.NatSubWitnessHelper
import Proof.TermAdmission.NatSubWitnessPoint

set_option autoImplicit false
namespace VLean.TermAdmission.NatSubWitness
open Core Core.Admission Core.Families
open NatAddWitness NatPredWitness
open Core.Families.Example.Natural (N L)
open NatAddGo (RecFacts BelowFacts goPoint)
open NatBeqUnit (unitPoint unitCtorPoint)
open NatWitnessOfNat (projPoint instPoint)

abbrev mulPrior : List Declaration := .point NatSubMatch.matchPoint :: predPrior
abbrev mulContext : Context := publishPoint predContext NatSubMatch.matchPoint
abbrev helperSubPrior : List Declaration := .point NatSubHelper.point :: mulPrior
abbrev helperSubContext : Context := publishPoint mulContext NatSubHelper.point
abbrev subPrior : List Declaration := .point NatSubPoint.subPoint :: helperSubPrior
abbrev subContext : Context := publishPoint helperSubContext NatSubPoint.subPoint

theorem predBase : NatPredMatch.Slots predContext := by
  have b := predSlots.base
  refine ⟨b.nat.point NatPredPoint.predPoint,⟨.inl b.units.ty,.inl b.units.unit⟩,?_,.inl b.cases,?_,?_,?_,?_⟩
  · exact ⟨b.numerals.basis.point (p := NatPredPoint.predPoint) (by decide),
      .inl b.numerals.projTypeAt,.inl b.numerals.instTypeAt,.inl b.numerals.projValueAt,
      .inl b.numerals.instValueAt,rfl,rfl,rfl,rfl⟩
  all_goals decide

theorem mulBase : NatPredMatch.Slots mulContext := by
  have b := predBase
  refine ⟨b.nat.point NatSubMatch.matchPoint,⟨.inl b.units.ty,.inl b.units.unit⟩,?_,.inl b.cases,?_,?_,?_,?_⟩
  · exact ⟨b.numerals.basis.point (p := NatSubMatch.matchPoint) (by decide),
      .inl b.numerals.projTypeAt,.inl b.numerals.instTypeAt,.inl b.numerals.projValueAt,
      .inl b.numerals.instValueAt,rfl,rfl,rfl,rfl⟩
  all_goals decide

theorem reachesMul : Admits mulPrior mulContext :=
  .point reachesPred (freshName (by decide))
    (NatSubMatch.matchStepFor predPrior predBase (freshIndex reachesPred (by decide))).dispatch


theorem recFactsPublished {G : Context} (h : RecFacts G) (roles : Roles) :
    RecFacts (published roles G NatWitnessOfNat.block) := by
  refine ⟨h.nat.published roles NatWitnessOfNat.block,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.kindRec
  · exact h.kindCtor
  · exact h.privRec
  · exact h.privCtor
  · exact h.privRhs
  · exact h.univRec
  · exact .inl h.recData
  · exact .inl h.recItem
  · exact .inl h.ctorOf
  · exact .inl h.ctorData
  · exact h.succClass
  · exact h.succElim

theorem belowFactsPublished {G : Context} (h : BelowFacts G) (roles : Roles) :
    BelowFacts (published roles G NatWitnessOfNat.block) :=
  ⟨.inl h.declared,h.value,h.plain,h.noElim⟩

theorem subRecFacts : RecFacts mulContext := by
  have r1 := (matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point (by decide) (by decide)
  have r2 := (r1.point unitPoint (by decide) (by decide)).point unitCtorPoint (by decide) (by decide)
  have r3 := recFactsPublished r2 (Reserved.roles (canonical unitCtorPrior))
  have r4 := (r3.point projPoint (by decide) (by decide)).point instPoint (by decide) (by decide)
  exact (((r4.point NatPredMatch.matchPoint (by decide) (by decide)).point NatPredPoint.predPoint
    (by decide) (by decide)).point NatSubMatch.matchPoint (by decide) (by decide))

theorem subBelowFacts : BelowFacts mulContext := by
  have r1 := (matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)
  have r2 := (r1.point unitPoint (by decide)).point unitCtorPoint (by decide)
  have r3 := belowFactsPublished r2 (Reserved.roles (canonical unitCtorPrior))
  have r4 := (r3.point projPoint (by decide)).point instPoint (by decide)
  exact (((r4.point NatPredMatch.matchPoint (by decide)).point NatPredPoint.predPoint
    (by decide)).point NatSubMatch.matchPoint (by decide))

theorem helperBelowSucc : NatSubHelper.BelowSuccAt mulContext :=
  ⟨NatAddGo.residualAt L L NatAddPoint.motive NatSubHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar subBelowFacts subRecFacts L L belowLevelOne (p := NatAddPoint.motive) rfl 1 N⟩

theorem helperSlots : NatSubHelper.Slots mulContext := by
  refine ⟨mulBase,.inl (.inr ⟨rfl,rfl,rfl⟩),?_,NatSubMatch.matchAfter predContext,?_,?_,rfl,?_,?_,?_⟩
  · iterate 10 refine Or.inl ?_
    exact matchBelowFacts.declared
  · iterate 9 refine Or.inl ?_
    exact brecSlots.basis.pprod
  · iterate 9 refine Or.inl ?_
    exact brecSlots.mkTy
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData


theorem reachesSubHelper : Admits helperSubPrior helperSubContext :=
  .point reachesMul (freshName (by decide))
    (NatSubHelper.step helperSlots helperBelowSucc (freshIndex reachesMul (by decide))).dispatch

theorem subAuthenticated :
    Reserved.pointMatches (canonical helperSubPrior) NatSubPoint.subPoint = true := by decide

theorem subBrecTy : helperSubContext.1.constType 14 1 NatAddBrecOn.brecType 0 := by
  iterate 9 refine Or.inl ?_
  exact .inr ⟨rfl,rfl,rfl⟩

theorem reachesSub : Admits subPrior subContext :=
  .point reachesSubHelper (freshName (by decide))
    (NatSubPoint.step (helperSlots.base.nat.point NatSubHelper.point) subBrecTy (.inr ⟨rfl,rfl,rfl⟩)
      subAuthenticated (freshIndex reachesSubHelper (by decide))).dispatch

section Results
open Core.Recursive (baseFull)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (oneLiteral twoLiteral zeroLiteral boundedOne)

theorem subClass : subContext.1.natOpClass 39 = 2 := by decide
theorem subDeclared : subContext.1.constType 39 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩

private theorem addTwo : Sum oneLiteral oneLiteral twoLiteral :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

private theorem absentSteps (H : Context) (n : Nat) (x : Literal) (same : x.expr = .natLit n) :
    let absent : ReadFlags := ⟨false,false⟩
    absent.steps (Core.Red H.1 H.2) (.natLit n) x.expr (.natLit n) ∧ absent.skips (.natLit n) x.expr (.natLit n) := by
  intro absent
  refine ⟨?_,?_⟩
  · intro bit hit
    cases bit <;> contradiction
  · intro bit _
    cases bit
    · rfl
    · exact same

/-- `Nat.sub 2 1` reduces to `1`. -/
theorem reducesTwoOne :
    Core.Red subContext.1 subContext.2 (app₂ 39 (.natLit 2) (.natLit 1)) (.natLit 1) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps subContext 2 twoLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps subContext 1 oneLiteral rfl
  exact baseFull (.red_nat_sub 39 0 NatAddPoint.addType (.natLit 2) (.natLit 1) (.natLit 2) (.natLit 1)
    twoLiteral oneLiteral oneLiteral boundedOne subClass subDeclared absent absent s1 k1 s2 k2 addTwo ⟨rfl,rfl⟩)

/-- `Nat.sub 1 2` truncates to `0`. -/
theorem reducesOneTwo :
    Core.Red subContext.1 subContext.2 (app₂ 39 (.natLit 1) (.natLit 2)) (.natLit 0) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps subContext 1 oneLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps subContext 2 twoLiteral rfl
  exact baseFull (.red_nat_sub_trunc 39 0 NatAddPoint.addType (.natLit 1) (.natLit 2) (.natLit 1) (.natLit 2)
    oneLiteral twoLiteral zeroLiteral oneLiteral (by unfold natBounded; decide) subClass subDeclared absent absent
    s1 k1 s2 k2 rfl (by decide) addTwo ⟨rfl,rfl⟩)

end Results

theorem subCovered : ∀ d ∈ subPrior, Covered d := by
  intro d mem
  simp only [subPrior,helperSubPrior,mulPrior,predPrior,matchPrior',instPrior,projPrior,ofNatPrior,unitCtorPrior,
    unitPrior,brecPrior,goPrior,matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,
    List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (intro h; exact ((by decide : _ ∉ Reserved.protectedNames) h).elim)
    | (intro _; decide)
    | exact .inl (by decide)
    | exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)
    | skip

theorem subModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate subPrior)) := by
  have ax : AxiomHypothesis V subPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [subPrior,helperSubPrior,mulPrior,predPrior,matchPrior',instPrior,projPrior,ofNatPrior,unitCtorPrior,
      unitPrior,brecPrior,goPrior,matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,
      List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V subContext ⟨subPrior,reachesSub⟩ subCovered ax

/-- An admitted source history containing the protected Nat.sub, with literal subtractions that
do and do not truncate, and a model of its constants. -/
theorem reservedNatSubWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natSubName ∧
      canonical h.declarations p.index = some ConLeche.natSubName ∧
      Γ.1.natOpClass p.index = 2 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted subContext := ⟨subPrior,reachesSub⟩
  exact ⟨_,h,NatSubPoint.subPoint,.head _,rfl,by decide,subClass,subCovered,reducesTwoOne,reducesOneTwo,subModel⟩

end VLean.TermAdmission.NatSubWitness
