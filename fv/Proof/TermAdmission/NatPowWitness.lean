/- A source history that reaches the exact exported Nat.pow point, reusing
the authenticated product and numeral histories. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatPowPoint
import Proof.TermAdmission.NatMulWitness
import Proof.TermAdmission.NatBeqWitnessUnit

set_option autoImplicit false
namespace VLean.TermAdmission.NatPowWitness
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L U)
open NatMulWitness (mulPrior mulContext reachesMul keepBrecType mulRecFacts mulBelowFacts mulNumeralSlots)
open NatAddWitness (freshIndex freshName pprodParent pprodFields pprodIndData)
open NatBeqUnit (unitPoint unitCtorPoint)

abbrev unitPrior : List Declaration := .point unitPoint :: mulPrior
abbrev unitContext := publishPoint mulContext unitPoint
abbrev unitCtorPrior : List Declaration := .point unitCtorPoint :: unitPrior
abbrev unitCtorContext := publishPoint unitContext unitCtorPoint
abbrev matchPrior : List Declaration := .point NatPredMatch.matchPoint :: unitCtorPrior
abbrev matchContext := publishPoint unitCtorContext NatPredMatch.matchPoint
abbrev helperPrior : List Declaration := .point NatPowHelper.point :: matchPrior
abbrev helperContext := publishPoint matchContext NatPowHelper.point
abbrev powPrior : List Declaration := .point NatPowPoint.point :: helperPrior
abbrev powContext := publishPoint helperContext NatPowPoint.point

theorem reachesUnit : Admits unitPrior unitContext :=
  .point reachesMul (freshName (by decide))
    (NatBeqUnit.unitStep (keepBrecType (.inl NatAddWitness.brecSlots.basis.punit))
      (freshIndex reachesMul (by decide)) (fun _ => by decide))

theorem reachesUnitCtor : Admits unitCtorPrior unitCtorContext :=
  .point reachesUnit (freshName (by decide))
    (NatBeqUnit.unitCtorStep (keepBrecType (.inl (.inl (.inl (.inl (.inl NatAddWitness.punitUnit))))))
      (freshIndex reachesUnit (by decide)) (fun _ => by decide))

private theorem casesAtMul : mulContext.1.constType 11 1 NatAddWitnessCases.casesType 0 :=
  keepBrecType (.inl (.inl (.inl (NatAddWitnessCases.casesAfter NatAddWitness.belowContext))))

private theorem unitNumerals : NatWitnessOfNat.NumeralSlots unitCtorContext :=
  ⟨(mulNumeralSlots.basis.point (by decide)).point (by decide),
    .inl (.inl mulNumeralSlots.projTypeAt),.inl (.inl mulNumeralSlots.instTypeAt),
    .inl (.inl mulNumeralSlots.projValueAt),.inl (.inl mulNumeralSlots.instValueAt),rfl,rfl,rfl,rfl⟩

private theorem matchSlots : NatPredMatch.Slots unitCtorContext :=
  ⟨unitNumerals.basis.nat,NatBeqUnit.unitSlots _,unitNumerals,.inl (.inl casesAtMul),rfl,rfl,rfl,rfl⟩

theorem reachesMatch : Admits matchPrior matchContext :=
  .point reachesUnitCtor (freshName (by decide))
    (NatPredMatch.matchStepFor _ matchSlots (freshIndex reachesUnitCtor (by decide))).dispatch

private theorem matchNumerals : NatWitnessOfNat.NumeralSlots matchContext :=
  ⟨unitNumerals.basis.point (by decide),.inl unitNumerals.projTypeAt,.inl unitNumerals.instTypeAt,
    .inl unitNumerals.projValueAt,.inl unitNumerals.instValueAt,rfl,rfl,rfl,rfl⟩

private theorem keepMulType {i n : Nat} {t : Expr} {q : Nat}
    (h : mulContext.1.constType i n t q) : matchContext.1.constType i n t q :=
  .inl (.inl (.inl h))

private theorem helperSlots : NatPowHelper.Slots matchContext := by
  refine ⟨⟨matchNumerals.basis.nat,⟨.inl matchSlots.units.ty,.inl matchSlots.units.unit⟩,matchNumerals,
    .inl matchSlots.cases,rfl,rfl,rfl,rfl⟩,?_,.inr ⟨rfl,rfl,rfl⟩,?_,?_,?_,rfl,?_,?_,?_⟩
  · exact keepMulType (keepBrecType NatAddWitness.helperSlots.belowTy)
  · exact keepMulType (.inr ⟨rfl,rfl,rfl⟩)
  · exact keepMulType (keepBrecType NatAddWitness.helperSlots.prodTy)
  · exact keepMulType (keepBrecType NatAddWitness.helperSlots.mkTy)
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData

private theorem belowSucc : NatPowHelper.BelowSuccAt matchContext := by
  have r := ((mulRecFacts.point unitPoint (by decide) (by decide)).point unitCtorPoint (by decide)
    (by decide)).point NatPredMatch.matchPoint (by decide) (by decide)
  have b := ((mulBelowFacts.point unitPoint (by decide)).point unitCtorPoint (by decide)).point
    NatPredMatch.matchPoint (by decide)
  exact ⟨NatAddGo.residualAt L L NatPowHelper.motive NatPowHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar b r L L NatAddWitness.belowLevelOne (p := NatPowHelper.motive) rfl 1 N⟩

theorem reachesHelper : Admits helperPrior helperContext :=
  .point reachesMatch (freshName (by decide))
    (NatPowHelper.step helperSlots belowSucc (freshIndex reachesMatch (by decide))).dispatch

theorem powAuthenticated :
    Reserved.pointMatches (canonical helperPrior) NatPowPoint.point = true := by decide

theorem reachesPow : Admits powPrior powContext :=
  .point reachesHelper (freshName (by decide))
    (NatPowPoint.step (matchNumerals.basis.nat.point NatPowHelper.point)
      (.inl (keepMulType (keepBrecType (.inr ⟨rfl,rfl,rfl⟩)))) (.inr ⟨rfl,rfl,rfl⟩)
      powAuthenticated (freshIndex reachesHelper (by decide))).dispatch

theorem powCanonical : canonical powPrior 44 = some ConLeche.natPowName := by decide

theorem powCovered : ∀ d ∈ powPrior, Covered d := by
  intro d mem
  simp only [powPrior,helperPrior,matchPrior,unitCtorPrior,unitPrior,List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rest
  · intro _; decide
  · intro h; exact ((by decide : NatPowHelper.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatPredMatch.matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : unitCtorPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : unitPoint.name ∉ Reserved.protectedNames) h).elim
  · exact NatMulWitness.mulCovered _ (by simpa only [List.mem_cons] using rest)

open Core.Arithmetic Core.Primitive
open NaturalLiteral (zeroLiteral oneLiteral twoLiteral boundedOne)

theorem reducesTwoZero : Core.Red powContext.1 powContext.2 (app₂ 44 (.natLit 2) (.natLit 0)) (.natLit 1) := by
  let absent : ReadFlags := ⟨false,false⟩
  have ty : powContext.1.constType 44 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have none (t : Expr) : absent.steps (Core.Red powContext.1 powContext.2) t t t := by
    intro bit hit
    cases bit <;> contradiction
  have same (t : Expr) : absent.skips t t t := by
    intro bit _
    cases bit <;> rfl
  exact baseFull (.red_nat_pow 44 0 NatAddPoint.addType (.natLit 2) (.natLit 0) (.natLit 2) (.natLit 0)
    twoLiteral zeroLiteral oneLiteral boundedOne rfl ty absent absent (none _) (same _) (none _) (same _)
    (by decide) (by decide) (by unfold PowerSize; decide) (.nat_power_zero _ rfl rfl) ⟨rfl,rfl⟩)

theorem powModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate powPrior)) := by
  have ax : AxiomHypothesis V powPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [powPrior,helperPrior,matchPrior,unitCtorPrior,unitPrior,
      List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
      eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V powContext ⟨powPrior,reachesPow⟩ powCovered ax

theorem reservedNatPowWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natPowName ∧
      canonical h.declarations p.index = some ConLeche.natPowName ∧
      Γ.1.natOpClass p.index = 7 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 0)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted powContext := ⟨powPrior,reachesPow⟩
  exact ⟨_,h,NatPowPoint.point,.head _,rfl,powCanonical,rfl,powCovered,reducesTwoZero,powModel V⟩

end VLean.TermAdmission.NatPowWitness
