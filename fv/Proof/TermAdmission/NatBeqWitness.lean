/- Assembly of an admitted Nat.beq history and literal results. After the Bool block at slots 15
to 18 come Unit and Unit.unit at 22 and 23, then Nat.beq.match_1, Nat.beq._f and Nat.beq at 24,
25 and 26. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatBleWitness
import Proof.TermAdmission.NatBeqWitnessUnit
import Proof.TermAdmission.NatBeqWitnessMatch
import Proof.TermAdmission.NatBeqWitnessHelper
import Proof.TermAdmission.NatBeqWitnessPoint

set_option autoImplicit false
namespace VLean.TermAdmission.NatBeqWitness
open Core Core.Admission Core.Families
open NatAddWitness NatBleWitness
open Core.Families.Example.Natural (N L)
open NatAddGo (RecFacts BelowFacts goPoint)
open NatBeqUnit (unitPoint unitCtorPoint)

abbrev unitPrior : List Declaration := .point unitPoint :: boolPrior
abbrev unitContext : Context := publishPoint boolContext unitPoint
abbrev unitCtorPrior : List Declaration := .point unitCtorPoint :: unitPrior
abbrev unitCtorContext : Context := publishPoint unitContext unitCtorPoint
abbrev matchBeqPrior : List Declaration := .point NatBeqMatch.matchPoint :: unitCtorPrior
abbrev matchBeqContext : Context := publishPoint unitCtorContext NatBeqMatch.matchPoint
abbrev helperBeqPrior : List Declaration := .point NatBeqHelper.point :: matchBeqPrior
abbrev helperBeqContext : Context := publishPoint matchBeqContext NatBeqHelper.point
abbrev beqPrior : List Declaration := .point NatBeqPoint.beqPoint :: helperBeqPrior
abbrev beqContext : Context := publishPoint helperBeqContext NatBeqPoint.beqPoint

theorem unitAuthenticated : Reserved.pointMatches (canonical boolPrior) unitPoint = true := by decide
theorem unitCtorAuthenticated : Reserved.pointMatches (canonical unitPrior) unitCtorPoint = true := by decide

theorem reachesUnit : Admits unitPrior unitContext :=
  .point (reachesBool goStep) (freshName (by decide))
    (NatBeqUnit.unitStep (.inl (.inl brecSlots.basis.punit))
      (freshIndex (reachesBool goStep) (by decide)) (fun _ => unitAuthenticated))

theorem reachesUnitCtor : Admits unitCtorPrior unitCtorContext :=
  .point reachesUnit (freshName (by decide))
    (NatBeqUnit.unitCtorStep (.inl (.inl (.inl (.inl (.inl (.inl punitUnit))))))
      (freshIndex reachesUnit (by decide)) (fun _ => unitCtorAuthenticated))

theorem natUnit : NatAddWitnessCases.NatSlots unitCtorContext :=
  (natBool.point unitPoint).point unitCtorPoint

theorem reachesBeqMatch : Admits matchBeqPrior matchBeqContext :=
  .point reachesUnitCtor (freshName (by decide))
    (NatBeqMatch.matchStepFor unitCtorPrior natUnit (NatBeqUnit.unitSlots boolContext) (.inl (.inl casesBool))
      (freshIndex reachesUnitCtor (by decide))).dispatch


theorem beqRecFacts : RecFacts matchBeqContext :=
  ((((recFactsPublished ((matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point
    (by decide) (by decide)) _).point unitPoint (by decide) (by decide)).point unitCtorPoint
    (by decide) (by decide)).point NatBeqMatch.matchPoint (by decide) (by decide))

theorem beqBelowFacts : BelowFacts matchBeqContext :=
  ((((belowFactsPublished ((matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)) _).point
    unitPoint (by decide)).point unitCtorPoint (by decide)).point NatBeqMatch.matchPoint (by decide))

theorem helperSlots : NatBeqHelper.Slots matchBeqContext := by
  refine ⟨natUnit.point NatBeqMatch.matchPoint,?_,NatBeqMatch.matchAfter unitCtorContext,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl matchBelowFacts.declared)))))
  · exact .inl (.inl (.inl (.inl (.inl brecSlots.basis.pprod))))
  · exact .inl (.inl (.inl (.inl (.inl brecSlots.mkTy))))
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData
  · exact .inl (.inl (.inl boolFormerType))
  · exact .inl (.inl (.inl boolTrueType))
  · exact .inl (.inl (.inl boolFalseType))
  · exact ⟨.inl (NatBeqUnit.unitSlots boolContext).ty,.inl (NatBeqUnit.unitSlots boolContext).unit⟩

theorem helperBelowSucc : NatBleHelper.BelowSuccAt matchBeqContext :=
  ⟨NatAddGo.residualAt L L NatBleHelper.motive NatBleHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar beqBelowFacts beqRecFacts L L belowLevelOne (p := NatBleHelper.motive) rfl 0 N⟩

theorem reachesBeqHelper : Admits helperBeqPrior helperBeqContext :=
  .point reachesBeqMatch (freshName (by decide))
    (NatBeqHelper.step helperSlots helperBelowSucc (freshIndex reachesBeqMatch (by decide))).dispatch

theorem beqAuthenticated :
    Reserved.pointMatches (canonical helperBeqPrior) NatBeqPoint.beqPoint = true := by decide

theorem beqSlots : NatBeqPoint.Slots helperBeqContext :=
  ⟨helperSlots.nat.point NatBeqHelper.point,
   .inl (.inl (.inl (.inl boolFormerType))),
   .inl (.inl (.inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))))),
   .inr ⟨rfl,rfl,rfl⟩⟩

theorem reachesBeq : Admits beqPrior beqContext :=
  .point reachesBeqHelper (freshName (by decide))
    (NatBeqPoint.step beqSlots beqAuthenticated (freshIndex reachesBeqHelper (by decide))).dispatch


section Results
open Core.Recursive (baseFull)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (oneLiteral twoLiteral)

theorem trueAddress : beqContext.1.boolCtorAddress 17 = some true := by decide
theorem falseAddress : beqContext.1.boolCtorAddress 16 = some false := by decide
theorem beqClass : beqContext.1.natOpClass 26 = 8 := by decide
theorem beqDeclared : beqContext.1.constType 26 0 NatBeqPoint.beqType 0 := .inr ⟨rfl,rfl,rfl⟩
theorem trueDeclared : beqContext.1.constType 17 0 NatBleHelper.B 0 :=
  .inl (.inl (.inl (.inl (.inl boolTrueType))))
theorem falseDeclared : beqContext.1.constType 16 0 NatBleHelper.B 0 :=
  .inl (.inl (.inl (.inl (.inl boolFalseType))))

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

/-- `Nat.beq 1 1` reduces to `Bool.true` in the admitted history. -/
theorem reducesOneOne :
    Core.Red beqContext.1 beqContext.2 (app₂ 26 (.natLit 1) (.natLit 1)) (.const 17 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps beqContext 1 oneLiteral rfl
  exact baseFull (.red_nat_beq_true 26 0 NatBeqPoint.beqType (.natLit 1) (.natLit 1) (.natLit 1) (.natLit 1)
    oneLiteral oneLiteral beqClass beqDeclared absent absent s1 k1 s1 k1 17 0 NatBleHelper.B trueAddress
    trueDeclared rfl ⟨rfl,rfl⟩)

/-- `Nat.beq 0 0` reduces to `Bool.true`. -/
theorem reducesZeroZero :
    Core.Red beqContext.1 beqContext.2 (app₂ 26 (.natLit 0) (.natLit 0)) (.const 17 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps beqContext 0 NaturalLiteral.zeroLiteral rfl
  exact baseFull (.red_nat_beq_true 26 0 NatBeqPoint.beqType (.natLit 0) (.natLit 0) (.natLit 0) (.natLit 0)
    NaturalLiteral.zeroLiteral NaturalLiteral.zeroLiteral beqClass beqDeclared absent absent s1 k1 s1 k1
    17 0 NatBleHelper.B trueAddress trueDeclared rfl ⟨rfl,rfl⟩)

/-- `Nat.beq 1 2` reduces to `Bool.false`. -/
theorem reducesOneTwo :
    Core.Red beqContext.1 beqContext.2 (app₂ 26 (.natLit 1) (.natLit 2)) (.const 16 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps beqContext 1 oneLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps beqContext 2 twoLiteral rfl
  exact baseFull (.red_nat_beq_less 26 0 NatBeqPoint.beqType (.natLit 1) (.natLit 2) (.natLit 1) (.natLit 2)
    oneLiteral twoLiteral beqClass beqDeclared absent absent s1 k1 s2 k2 16 0 NatBleHelper.B falseAddress
    falseDeclared oneLiteral (by decide) addTwo ⟨rfl,rfl⟩)

/-- `Nat.beq 2 1` reduces to `Bool.false`. -/
theorem reducesTwoOne :
    Core.Red beqContext.1 beqContext.2 (app₂ 26 (.natLit 2) (.natLit 1)) (.const 16 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps beqContext 2 twoLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps beqContext 1 oneLiteral rfl
  exact baseFull (.red_nat_beq_greater 26 0 NatBeqPoint.beqType (.natLit 2) (.natLit 1) (.natLit 2) (.natLit 1)
    twoLiteral oneLiteral beqClass beqDeclared absent absent s1 k1 s2 k2 16 0 NatBleHelper.B falseAddress
    falseDeclared oneLiteral (by decide) addTwo ⟨rfl,rfl⟩)

end Results

theorem beqCovered : ∀ d ∈ beqPrior, Covered d := by
  intro d mem
  simp only [beqPrior,helperBeqPrior,matchBeqPrior,unitCtorPrior,unitPrior,boolPrior,brecPrior,goPrior,
    matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; decide
  · intro h; exact ((by decide : NatBeqHelper.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatBeqMatch.matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : unitCtorPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : unitPoint.name ∉ Reserved.protectedNames) h).elim
  · exact .inr (.inl ⟨rfl,BoolWitness.exampleMember true,.head _,.inr rfl⟩)
  · intro h; exact ((by decide : NatAddBrecOn.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : goPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddWitnessCases.matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddWitnessCases.casesPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddBelow.point.name ∉ Reserved.protectedNames) h).elim
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)

theorem beqModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate beqPrior)) := by
  have ax : AxiomHypothesis V beqPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [beqPrior,helperBeqPrior,matchBeqPrior,unitCtorPrior,unitPrior,boolPrior,brecPrior,goPrior,
      matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,
      or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V beqContext ⟨beqPrior,reachesBeq⟩ beqCovered ax

/-- An admitted source history containing the protected Nat.beq, with literal reductions to both
Bool constructors and a model of its constants. -/
theorem reservedNatBeqWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBeqName ∧
      canonical h.declarations p.index = some ConLeche.natBeqName ∧
      Γ.1.natOpClass p.index = 8 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 16 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted beqContext := ⟨beqPrior,reachesBeq⟩
  exact ⟨_,h,NatBeqPoint.beqPoint,.head _,rfl,by decide,beqClass,trueAddress,falseAddress,beqCovered,
    reducesOneOne,reducesZeroZero,reducesOneTwo,reducesTwoOne,beqModel⟩

end VLean.TermAdmission.NatBeqWitness
