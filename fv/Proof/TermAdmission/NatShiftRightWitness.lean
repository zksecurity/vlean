/- The right-shift admission extends the division history with the
   exported division class instances and the shared shift matcher. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatDivisionWitnessAssembly
import Proof.TermAdmission.NatWitnessHDiv
import Proof.TermAdmission.NatShiftRightWitnessHelper
import Proof.TermAdmission.NatShiftLeftWitnessRows

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatShiftRightWitness
open Core Core.Admission Core.Families Core.Arithmetic Core.Primitive
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatDivisionWitness (divPrior divContext reachesDiv MatchSuccAdd numeralTyped)
open NatDivMatcherPrefix (HEqStep)
open NatAddWitness (freshIndex freshName)
open NatShiftWitness (matchPoint)
open NaturalLiteral (oneLiteral twoLiteral boundedOne boundedTwo)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)
private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

abbrev divClassPrior := .family NatWitnessDiv.block :: divPrior
abbrev divClassContext := published (Reserved.roles (canonical divPrior)) divContext NatWitnessDiv.block
abbrev projPrior := .point NatWitnessDiv.projPoint :: divClassPrior
abbrev projContext := publishPoint divClassContext NatWitnessDiv.projPoint
abbrev instDiv := NatWitnessDiv.instPoint 187
abbrev instDivPrior := .point instDiv :: projPrior
abbrev instDivContext := publishPoint projContext instDiv
abbrev hdivPrior := .family NatWitnessHDiv.block :: instDivPrior
abbrev hdivContext := published (Reserved.roles (canonical instDivPrior)) instDivContext NatWitnessHDiv.block
abbrev hprojPrior := .point NatWitnessHDiv.projPoint :: hdivPrior
abbrev hprojContext := publishPoint hdivContext NatWitnessHDiv.projPoint
abbrev hinstPrior := .point NatWitnessHDiv.instPoint :: hprojPrior
abbrev hinstContext := publishPoint hprojContext NatWitnessHDiv.instPoint
abbrev matchPrior := .point matchPoint :: hinstPrior
abbrev matchContext := publishPoint hinstContext matchPoint
abbrev helperPrior := .point NatShiftRightHelper.point :: matchPrior
abbrev helperContext := publishPoint matchContext NatShiftRightHelper.point
def point : Point :=
  ⟨124,ConLeche.natShiftRightName,0,NatAddPoint.addType,.definition (NatAddPoint.binaryBrecValue 123)⟩
abbrev prior := .point point :: helperPrior
abbrev context := publishPoint helperContext point

private def divEntries : List Entry :=
  let m := NatWitnessDiv.member
  [⟨m.former,.former 0,1⟩,⟨NatWitnessDiv.ctor.toConstant,.ctor 0 0,1⟩,⟨m.recursor,.recursor 0,2⟩]
private def hdivEntries : List Entry :=
  let m := NatWitnessHDiv.member
  [⟨m.former,.former 0,3⟩,⟨NatWitnessHDiv.ctor.toConstant,.ctor 0 0,3⟩,⟨m.recursor,.recursor 0,4⟩]

theorem reachesClass (cert : HEqStep) (add : MatchSuccAdd) : Admits divClassPrior divClassContext := by
  have r := reachesDiv cert add
  refine .family r ?_ ?_ (fun _ _ _ => by decide) (NatWitnessDiv.familyStep _ _)
  · intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ divEntries at mem
    simp only [divEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem cls : NatWitnessDiv.Slots divClassContext := NatWitnessDiv.publishedSlots _ _

theorem reachesProj (cert : HEqStep) (add : MatchSuccAdd) : Admits projPrior projContext :=
  let r := reachesClass cert add
  .point r (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessDiv.projStep cls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessDiv.projPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesInst (cert : HEqStep) (add : MatchSuccAdd) : Admits instDivPrior instDivContext := by
  have r := reachesProj cert add
  have n := NatDivisionWitness.matchNat.former
  have d : divContext.1.constType 187 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessDiv.instStep ⟨cls.point (by decide),by keepRead,by keepRead⟩ (freshIndex r (by decide))
      (fun h => ((by decide : instDiv.name ∉ Reserved.protectedNames) h).elim)))

private theorem opBefore : NatWitnessOutParam.Slots instDivContext := by
  let s := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
  exact ⟨by have := s.type; keepRead,by have := s.value; keepRead,rfl,rfl⟩

theorem reachesHDiv (cert : HEqStep) (add : MatchSuccAdd) : Admits hdivPrior hdivContext := by
  have r := reachesInst cert add
  refine .family r ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHDiv.familyStep _ _ opBefore (by decide))
  · intro e mem
    change e ∈ hdivEntries at mem
    simp only [hdivEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ hdivEntries at mem
    simp only [hdivEntries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem hcls : NatWitnessHDiv.Slots hdivContext := NatWitnessHDiv.publishedSlots _ _
private theorem opAt : NatWitnessOutParam.Slots hdivContext := ⟨.inl opBefore.type,opBefore.value,rfl,rfl⟩

theorem reachesHProj (cert : HEqStep) (add : MatchSuccAdd) : Admits hprojPrior hprojContext :=
  let r := reachesHDiv cert add
  .point r (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessHDiv.projStep opAt hcls (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHDiv.projPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesHInst (cert : HEqStep) (add : MatchSuccAdd) : Admits hinstPrior hinstContext := by
  have r := reachesHProj cert add
  have a := cls.former
  have b : projContext.1.constType 143 1 NatWitnessDiv.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatWitnessHDiv.instStep ⟨hcls.point (by decide),opAt.point (by decide),by keepRead,by keepRead⟩
      (freshIndex r (by decide))
      (fun h => ((by decide : NatWitnessHDiv.instPoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem beforeNat : NatAddWitnessCases.NatSlots hinstContext := by
  let s := NatDivisionWitness.matchNat
  exact ⟨by have := s.former; keepRead,by have := s.zero; keepRead,
    by have := s.succ; keepRead,by have := s.recursor; keepRead⟩

private theorem beforeNumerals : NatWitnessOfNat.NumeralSlots hinstContext := by
  let s := NatDivisionWitness.matchNumeral
  exact ⟨⟨beforeNat,by have := s.basis.data; keepRead,by have := s.basis.parent; keepRead,
      by have := s.basis.fields; keepRead,rfl,by have := s.basis.former; keepRead,by have := s.basis.ctor; keepRead⟩,
    by have := s.projTypeAt; keepRead,by have := s.instTypeAt; keepRead,
    by have := s.projValueAt; keepRead,by have := s.instValueAt; keepRead,rfl,rfl,rfl,rfl⟩

theorem reachesMatch (cert : HEqStep) (add : MatchSuccAdd) : Admits matchPrior matchContext := by
  have r := reachesHInst cert add
  have t := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatShiftWitness.matchStep
    ⟨beforeNat,by keepRead,beforeNumerals,rfl,⟨⟨1,0,_,rfl,beforeNat.zero⟩,⟨2,0,_,rfl,beforeNat.succ⟩⟩,rfl,rfl⟩
    (freshIndex r (by decide))))

private theorem nat : NatAddWitnessCases.NatSlots matchContext := beforeNat.point matchPoint
private theorem numerals : NatWitnessOfNat.NumeralSlots matchContext :=
  ⟨beforeNumerals.basis.point (by decide),.inl beforeNumerals.projTypeAt,.inl beforeNumerals.instTypeAt,
    .inl beforeNumerals.projValueAt,.inl beforeNumerals.instValueAt,rfl,rfl,rfl,rfl⟩

private theorem recReads : NatAddGo.RecFacts matchContext := by
  let r := NatDivMatcherPrefix.recFacts
  exact ⟨nat,rfl,rfl,rfl,rfl,rfl,rfl,by have := r.recData; keepRead,by have := r.recItem; keepRead,
    by have := r.ctorOf; keepRead,by have := r.ctorData; keepRead,rfl,rfl⟩
private theorem belowReads : NatAddGo.BelowFacts matchContext := by
  let r := NatDivisionWitness.matchBelow
  exact ⟨by have := r.declared; keepRead,by have := r.value; keepRead,rfl,rfl⟩

local macro "levelZero" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem operatorLevels :
    LInstS NatWitnessHDiv.projType [.zero,.zero,.zero] (NatShiftHelper.operatorType 145 81) := by levelZero
private theorem adapterLevels :
    LInstS NatWitnessHDiv.instType [.zero] (NatShiftHelper.adapterType 140 145) := by levelZero

private theorem typedClasses : NatWitnessBinary.Slots matchContext NatShiftRightHelper.pin 140 145 81 := by
  have h : hprojContext.1.constType 148 3 NatWitnessHDiv.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have m : instDivContext.1.constType 144 0 NatWitnessDiv.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have ops : NatWitnessOutParam.Slots matchContext :=
    ⟨by have := opAt.type; keepRead,by have := opAt.value; keepRead,rfl,rfl⟩
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (.inl (.inl h)) operatorLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (.inl (.inr ⟨rfl,rfl,rfl⟩)) adapterLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (by have := m; keepRead) rfl rfl rfl,
    NatWitnessOutParam.outConv ops .zero⟩

private theorem helperSlots : NatShiftRightHelper.Slots matchContext := by
  let b := NatDivisionWitness.pprodReads
  have m12 : NatAddWitness.matchContext.1.constType 12 1 NatAddWitnessCases.MatchOne.matchType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact ⟨⟨nat,belowReads.declared,by keepRead,by have := b.prodTy; keepRead,
    by have := b.mkTy; keepRead,rfl,by have := b.parent; keepRead,by have := b.fields; keepRead,
    by have := b.ind; keepRead⟩,.inr ⟨rfl,rfl,rfl⟩,
    numeralTyped numerals rfl rfl rfl 0 (by unfold natBounded; decide),
    fun _ ta ca => NatWitnessBinary.checked nat typedClasses ta
      (numeralTyped numerals rfl rfl rfl 2 boundedTwo) ca rfl⟩

theorem reachesHelper (cert : HEqStep) (add : MatchSuccAdd) : Admits helperPrior helperContext :=
  let r := reachesMatch cert add
  .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatShiftRightHelper.step helperSlots
    (NatAddWitness.helperBelowSucc recReads belowReads) (freshIndex r (by decide))))

theorem reaches (cert : HEqStep) (add : MatchSuccAdd) : Admits prior context := by
  have r := reachesHelper cert add
  have brecTy : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hit : Reserved.pointMatches (canonical helperPrior) point = true := by decide
  refine .point r (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (.admit (freshIndex r (by decide)) (fun _ => hit) ⟨rfl,rfl,by decide⟩ L
      (NatAddPoint.formed (nat.point NatShiftRightHelper.point)) ?_ (fun _ h => nomatch h)))
  intro value hs
  obtain rfl : NatAddPoint.binaryBrecValue 123 = value := Option.some.inj hs
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddPoint.checkedBinaryBrec (nat.point NatShiftRightHelper.point)
    (by keepRead) (.inr ⟨rfl,rfl,rfl⟩),.inl rfl⟩

theorem covered : ∀ d ∈ prior, ArithmeticCovered d := by decide
theorem outside : ¬ Covered (.point point) := by decide
theorem authenticated : canonical prior 124 = some ConLeche.natShiftRightName := by decide

private def flags : ReadFlags := ⟨false,false⟩
private theorem noSteps (l : Literal) : flags.steps (Core.Red context.1 context.2) l.expr l.expr l.expr := by
  intro b yes; cases b <;> contradiction
private theorem noSkips (l : Literal) : flags.skips l.expr l.expr l.expr := by
  intro b _; cases b <;> rfl

theorem reduces : Core.Red context.1 context.2 (app₂ 124 (.natLit 2) (.natLit 1)) (.natLit 1) := by
  have shift : NatShift twoLiteral.digits oneLiteral.digits 0 1 true 1 :=
    .nat_shift_right 0 (by decide) (.nat_shift_nil (by decide) true) (by decide)
      ⟨0,1,0,0,by decide,by decide,rfl,by decide,by decide,rfl,rfl⟩
  have count : ShiftCount 0 1 (digit oneLiteral.digits 0) (digit oneLiteral.digits 1) :=
    ⟨by decide,0,by decide,by decide,rfl,rfl⟩
  exact baseFull (.red_nat_shift_right 124 0 point.type twoLiteral.expr oneLiteral.expr twoLiteral.expr oneLiteral.expr
    twoLiteral oneLiteral oneLiteral boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩)
    flags flags (noSteps _) (noSkips _) (noSteps _) (noSkips _) 0 1 (by decide) (by decide) count
    (by decide) (by decide) shift ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatShiftRightWitness
