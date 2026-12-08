/- Assembly of an admitted Nat.ble history and a literal result. Bool sits at slots 15 to 18,
then Nat.ble.match_1, Nat.ble._f and Nat.ble at 19, 20 and 21. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.NatBleWitnessMatch
import Proof.TermAdmission.NatBleWitnessHelper
import Proof.TermAdmission.NatBleWitnessPoint
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatBleWitness
open Core Core.Admission Core.Families
open NatAddWitness
open Core.Families.Example.Natural (N L)
open NatAddGo (RecFacts BelowFacts goPoint)

theorem recFactsPublished {G : Context} (h : RecFacts G) (roles : Roles) :
    RecFacts (published roles G boolBlock) := by
  refine ⟨h.nat.published roles boolBlock,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
    BelowFacts (published roles G boolBlock) :=
  ⟨.inl h.declared,h.value,h.plain,h.noElim⟩

abbrev matchBlePrior : List Declaration := .point NatBleMatch.matchPoint :: boolPrior
abbrev matchBleContext : Context := publishPoint boolContext NatBleMatch.matchPoint
abbrev helperBlePrior : List Declaration := .point NatBleHelper.point :: matchBlePrior
abbrev helperBleContext : Context := publishPoint matchBleContext NatBleHelper.point
abbrev blePrior : List Declaration := .point NatBlePoint.blePoint :: helperBlePrior
abbrev bleContext : Context := publishPoint helperBleContext NatBlePoint.blePoint

theorem natBool : NatAddWitnessCases.NatSlots boolContext :=
  ((matchRecFacts.nat.point goPoint).point NatAddBrecOn.point).published _ boolBlock

theorem casesBool : boolContext.1.constType 11 1 NatAddWitnessCases.casesType 0 :=
  .inl (.inl (.inl (.inl (NatAddWitnessCases.casesAfter belowContext))))

theorem reachesBleMatch : Admits matchBlePrior matchBleContext :=
  .point (reachesBool goStep) (freshName (by decide))
    (NatBleMatch.matchStepFor boolPrior natBool casesBool (freshIndex (reachesBool goStep) (by decide))).dispatch

theorem boolFormerType : boolContext.1.constType 15 0 (.sort (.succ .zero)) 0 :=
  .inr ⟨⟨(BoolWitness.exampleMember true).former,.former 0,0⟩,by rw [boolBlockEntries]; exact .head _,rfl,rfl,rfl⟩

theorem boolFalseType : boolContext.1.constType 16 0 NatBleHelper.B 0 :=
  .inr ⟨⟨(BoolWitness.exampleLeft true).toConstant,.ctor 0 0,0⟩,by rw [boolBlockEntries]; exact .tail _ (.head _),
    rfl,rfl,rfl⟩

theorem boolTrueType : boolContext.1.constType 17 0 NatBleHelper.B 0 :=
  .inr ⟨⟨(BoolWitness.exampleRight true).toConstant,.ctor 0 1,0⟩,
    by rw [boolBlockEntries]; exact .tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem helperSlots : NatBleHelper.Slots matchBleContext := by
  refine ⟨natBool.point NatBleMatch.matchPoint,?_,NatBleMatch.matchAfter boolContext,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact .inl (.inl (.inl (.inl matchBelowFacts.declared)))
  · exact .inl (.inl (.inl brecSlots.basis.pprod))
  · exact .inl (.inl (.inl brecSlots.mkTy))
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData
  · exact .inl boolFormerType
  · exact .inl boolTrueType
  · exact .inl boolFalseType

theorem matchAuthenticated :
    Reserved.pointMatches (canonical boolPrior) NatBleMatch.matchPoint = true := by decide

theorem helperAuthenticated :
    Reserved.pointMatches (canonical matchBlePrior) NatBleHelper.point = true := by decide

theorem bleRecFacts : RecFacts matchBleContext :=
  (recFactsPublished ((matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point
    (by decide) (by decide)) _).point NatBleMatch.matchPoint (by decide) (by decide)

theorem bleBelowFacts : BelowFacts matchBleContext :=
  (belowFactsPublished ((matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)) _).point
    NatBleMatch.matchPoint (by decide)

theorem helperBelowSucc : NatBleHelper.BelowSuccAt matchBleContext :=
  ⟨NatAddGo.residualAt L L NatBleHelper.motive NatBleHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar bleBelowFacts bleRecFacts L L belowLevelOne (p := NatBleHelper.motive) rfl 0 N⟩

theorem reachesBleHelper : Admits helperBlePrior helperBleContext :=
  .point reachesBleMatch (freshName (by decide))
    (NatBleHelper.step helperSlots helperBelowSucc (freshIndex reachesBleMatch (by decide))).dispatch

theorem bleAuthenticated :
    Reserved.pointMatches (canonical helperBlePrior) NatBlePoint.blePoint = true := by decide

theorem bleSlots : NatBlePoint.Slots helperBleContext :=
  ⟨helperSlots.nat.point NatBleHelper.point,
   .inl (.inl boolFormerType),
   .inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))),
   .inr ⟨rfl,rfl,rfl⟩⟩

theorem reachesBle : Admits blePrior bleContext :=
  .point reachesBleHelper (freshName (by decide))
    (NatBlePoint.step bleSlots bleAuthenticated (freshIndex reachesBleHelper (by decide))).dispatch

section Results
open Core.Recursive (baseFull)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (oneLiteral twoLiteral boundedTwo)

theorem trueAddress : bleContext.1.boolCtorAddress 17 = some true := by decide
theorem falseAddress : bleContext.1.boolCtorAddress 16 = some false := by decide
theorem bleClass : bleContext.1.natOpClass 21 = 9 := by decide
theorem bleDeclared : bleContext.1.constType 21 0 NatBlePoint.bleType 0 := .inr ⟨rfl,rfl,rfl⟩
theorem trueDeclared : bleContext.1.constType 17 0 NatBleHelper.B 0 :=
  .inl (.inl (.inl boolTrueType))
theorem falseDeclared : bleContext.1.constType 16 0 NatBleHelper.B 0 :=
  .inl (.inl (.inl boolFalseType))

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

/-- `Nat.ble 1 2` reduces to `Bool.true` in the admitted history. -/
theorem reducesOneTwo :
    Core.Red bleContext.1 bleContext.2 (app₂ 21 (.natLit 1) (.natLit 2)) (.const 17 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps bleContext 1 oneLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps bleContext 2 twoLiteral rfl
  exact baseFull (.red_nat_ble_true 21 0 NatBlePoint.bleType (.natLit 1) (.natLit 2) (.natLit 1) (.natLit 2)
    oneLiteral twoLiteral bleClass bleDeclared absent absent s1 k1 s2 k2 17 0 NatBleHelper.B trueAddress
    trueDeclared oneLiteral addTwo ⟨rfl,rfl⟩)

/-- `Nat.ble 2 1` reduces to `Bool.false`. -/
theorem reducesTwoOne :
    Core.Red bleContext.1 bleContext.2 (app₂ 21 (.natLit 2) (.natLit 1)) (.const 16 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps bleContext 2 twoLiteral rfl
  obtain ⟨s2,k2⟩ := absentSteps bleContext 1 oneLiteral rfl
  exact baseFull (.red_nat_ble_false 21 0 NatBlePoint.bleType (.natLit 2) (.natLit 1) (.natLit 2) (.natLit 1)
    twoLiteral oneLiteral bleClass bleDeclared absent absent s1 k1 s2 k2 16 0 NatBleHelper.B falseAddress
    falseDeclared oneLiteral (by decide) addTwo ⟨rfl,rfl⟩)

/-- `Nat.ble 0 0` reduces to `Bool.true`, with a zero gap. -/
theorem reducesZeroZero :
    Core.Red bleContext.1 bleContext.2 (app₂ 21 (.natLit 0) (.natLit 0)) (.const 17 []) := by
  let absent : ReadFlags := ⟨false,false⟩
  obtain ⟨s1,k1⟩ := absentSteps bleContext 0 NaturalLiteral.zeroLiteral rfl
  exact baseFull (.red_nat_ble_true 21 0 NatBlePoint.bleType (.natLit 0) (.natLit 0) (.natLit 0) (.natLit 0)
    NaturalLiteral.zeroLiteral NaturalLiteral.zeroLiteral bleClass bleDeclared absent absent s1 k1 s1 k1
    17 0 NatBleHelper.B trueAddress trueDeclared NaturalLiteral.zeroLiteral .nat_add_nil ⟨rfl,rfl⟩)

end Results

theorem bleCovered : ∀ d ∈ blePrior, Covered d := by
  intro d mem
  simp only [blePrior,helperBlePrior,matchBlePrior,boolPrior,brecPrior,goPrior,matchPrior,casesPrior,
    belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; decide
  · intro h; exact ((by decide : NatBleHelper.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatBleMatch.matchPoint.name ∉ Reserved.protectedNames) h).elim
  · exact .inr (.inl ⟨rfl,BoolWitness.exampleMember true,.head _,.inr rfl⟩)
  · intro h; exact ((by decide : NatAddBrecOn.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : goPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddWitnessCases.matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddWitnessCases.casesPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatAddBelow.point.name ∉ Reserved.protectedNames) h).elim
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)

theorem bleModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate blePrior)) := by
  have ax : AxiomHypothesis V blePrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [blePrior,helperBlePrior,matchBlePrior,boolPrior,brecPrior,goPrior,matchPrior,casesPrior,
      belowPrior,pprodPrior,punitPrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V bleContext ⟨blePrior,reachesBle⟩ bleCovered ax

/-- An admitted source history containing the protected Nat.ble, with literal reductions to both
Bool constructors and a model of its constants. -/
theorem reservedNatBleWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBleName ∧
      canonical h.declarations p.index = some ConLeche.natBleName ∧
      Γ.1.natOpClass p.index = 9 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted bleContext := ⟨blePrior,reachesBle⟩
  exact ⟨_,h,NatBlePoint.blePoint,.head _,rfl,by decide,bleClass,trueAddress,falseAddress,bleCovered,
    reducesOneTwo,reducesZeroZero,reducesTwoOne,bleModel⟩

end VLean.TermAdmission.NatBleWitness
