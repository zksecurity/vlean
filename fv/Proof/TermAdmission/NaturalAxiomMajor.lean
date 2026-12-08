/-
Two extras on the canonical Nat block. Both reuse NaturalLiteralExample's
setup of `before` as the context after direct recursive admission of Nat.
1. nonLiteralSuccessorIotaWitness: the successor-iota row fires with a
   non-literal major `.app Nat.succ (.natLit 1)`. NatSafe is discharged by
   the packing reduction that produces the literal 2.
2. naturalAxiomWitness: an axiom `n : Nat` is sequential in the admitted
   history. Nat.zero's typed availability realises the axiom value in every
   prefix interpretation.
-/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NaturalLiteralExample
import Proof.TermAdmission.Semantics
import Proof.TermAdmission.PublicAxiomMajors
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.TermAdmission.NaturalAxiomMajor
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.SetTheory hiding empty
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck)
open Core.Families.Example.Natural
  (N Z S L recType zType sType wrap succBody block member zeroCtor succCtor)
open CoreSoundness.IotaWitness (spine)
open NaturalLiteral (NatColumns boundedOne columnsBefore
  before reachesFamily succClass one R1 motive pred fired succClassAfter columnsAfter
  packTwo reduceFired checkLiteral checkFormer
  typedFormer typedZero typedSucc typedRec fixedConst shapeN motiveConversion
  shiftedRhsAt rhsLevelsAt instMotiveAt recLevelsAt instRecTypeAt)

/-! ## Shared admission step chassis -/

private theorem freshFour : Fresh before 4 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq


/-! ## Witness 1: non-literal successor-iota major -/

def majorNL : Expr := .app S (.natLit 1)
def bodyNL : Expr := .app (.app (.app (.app R1 motive) Z) pred) majorNL
def predNLPoint : Point := ⟨4,.str .anonymous "predSuccOne",0,N,.definition bodyNL⟩
abbrev afterNL := publishPoint before predNLPoint

theorem checkMajorNL : Core.Check before.1 before.2 majorNL N :=
  appCheck (Γ := before) (A := N) (B := N)
    (fixedConst typedSucc rfl rfl rfl) (checkLiteral columnsBefore 1 boundedOne)
    rfl (by decide) ⟨rfl,rfl⟩

theorem columnsAfterNL : NatColumns afterNL.1 :=
  ⟨columnsBefore.former,.inl typedFormer,columnsBefore.zero,.inl typedZero,columnsBefore.succ,
    .inl typedSucc⟩

theorem succClassAfterNL : afterNL.1.natOpClass 2 = 15 := succClass

/-- The non-literal iota row: `w.major = w.reduced = .app S (.natLit 1)`. -/
def rowNL : RecursorRows.Row :=
  ⟨3,2,0,1,[one],[],[motive,Z,pred],[],[],majorNL,majorNL,[],[.natLit 1],
    wrap succBody,shiftedRhsAt one⟩

/-- The branch after firing matches the literal case. -/
theorem firedEq : [].foldl Expr.app ([.natLit 1].foldl Expr.app
    ([motive,Z,pred].foldl Expr.app (shiftedRhsAt one))) = fired := rfl

theorem iotaRowNL :
    Recursive.IotaStep afterNL.1 afterNL.2 (Recursive.Full afterNL.1 afterNL.2) .succ bodyNL fired := by
  apply Recursive.IotaStep.red_iota_succ _ _ (.natLit 2) rowNL
  · exact ⟨rfl,rfl,spine 3 [one] [motive,Z,pred,majorNL],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact succClassAfterNL
  · exact baseFull (.nat_safe_red _ _ (packTwo columnsAfterNL) ⟨rfl,rfl⟩)
  · exact spine 2 [] [.natLit 1]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,succCtor,rfl,rfl,rfl,rfl,rfl⟩,rhsLevelsAt _,rfl⟩
  · left
    refine ⟨0,1,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,
      .inr ⟨member,.head _,succCtor,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,succCtor,.tail _ (.head _),rfl,rfl,rfl⟩,
      .inl typedRec,?_,.inl typedFormer,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem usesIotaSuccNL : Recursive.UsesIota afterNL.1 afterNL.2 .succ bodyNL fired :=
  ⟨_,iotaRowNL,fun _ h => h⟩

/-- Reducing the fired branch to `.natLit 1`: a pure beta chain, independent of slot 4. -/
theorem reduceFiredNL : Core.Red afterNL.1 afterNL.2 fired (.natLit 1) :=
  Recursive.betaChainRow (k := 5) rfl rfl

/-- The body `R1 motive Z pred (S 1)` checks at `.app motive majorNL`. -/
theorem checkBodyNL : Core.Check before.1 before.2 bodyNL (.app motive majorNL) := by
  have checkMotiveFn : Core.Check before.1 before.2 motive (.pi N (.sort L)) :=
    baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (.inst_skip _ _ _ rfl (by decide))
      checkFormer (.inl rfl) checkFormer
      (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  have checkZero : Core.Check before.1 before.2 Z N := fixedConst typedZero rfl rfl rfl
  have checkPredFn : Core.Check before.1 before.2 pred (.pi N (.pi N N)) := by
    have inner : Core.Check before.1 before.2 (.lam N (.fvar 0 N)) (.pi N N) :=
      baseFull (.check_lam _ _ _ _ _ _ 1 L (by decide) (.inst_skip _ _ _ rfl (by decide))
        checkFormer (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
        (.abs_skip _ _ _ _ (.snoc [] 1 _ (.nil 2)) (by decide)) (by decide) ⟨rfl,rfl⟩)
    exact baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (plugCorrect _ rfl _ 0 (by decide))
      checkFormer (.inl rfl) inner (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide))
      (by decide) ⟨rfl,rfl⟩)
  have toMotive : ∀ {x : Expr}, x.lbr = 0 →
      Core.DefEq before.1 before.2 N (.app motive x) true := by
    intro x lc
    exact baseFull (.defeq_symm _ _ true true (motiveConversion lc true) ⟨rfl,lc,.inr rfl⟩)
  have predConversion : Core.DefEq before.1 before.2 (.pi N (.pi N N))
      (.pi N (.pi (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1))))) true := by
    let x := Expr.fvar 0 N
    have inner : Core.DefEq before.1 before.2 (.pi N N)
        (.pi (.app motive x) (.app motive (.app S x))) true :=
      baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun _ => toMotive rfl) (by decide) (by decide)
        (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
        (fun _ => toMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
    exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)
  have applyMinor {f x A A' B : Expr} (fn : Core.Check before.1 before.2 f (.pi A B))
      (typed : Core.Check before.1 before.2 x A') (conv : Core.DefEq before.1 before.2 A' A true)
      (inst : Inst B [x] 0 B) (cl : closedPair (.app f x) B) :
      Core.Check before.1 before.2 (.app f x) B :=
    baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ => conv) inst cl)
  have start : Core.Check before.1 before.2 R1 (instRecTypeAt one) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl typedRec (recLevelsAt one) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before) (B := .pi zType (.pi sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    start checkMotiveFn rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check before.1 before.2 (.app (.app R1 motive) Z)
      (.pi (.pi N (.pi (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1)))))
        (.pi N (.app motive (.bvar 0)))) :=
    applyMinor f checkZero (toMotive rfl) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check before.1 before.2 (.app (.app (.app R1 motive) Z) pred)
      (.pi N (.app motive (.bvar 0))) :=
    applyMinor g checkPredFn predConversion (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  exact appCheck (Γ := before) (B := .app motive (.bvar 0)) j checkMajorNL rfl (by decide) ⟨rfl,rfl⟩

theorem stepNL : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before predNLPoint afterNL := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one ⟨_,checkFormer,.inl rfl⟩ ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkBodyNL,.inr (motiveConversion rfl false)⟩
  · intro v bad; cases bad

private theorem newNamesNL : NewNames [.family block] (.point predNLPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (predNLPoint.index,predNLPoint.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [(0,ConLeche.natName),(1,ConLeche.natZeroName),(2,ConLeche.natSuccName),
    (3,ConLeche.natName.str "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesNL : Admits [.point predNLPoint,.family block] afterNL :=
  .point reachesFamily newNamesNL stepNL.dispatch

/-! ## Witness 2: Nat axiom realised by Nat.zero -/

def axiomPoint : Point := ⟨4,.str .anonymous "n",0,N,.axiomDecl⟩
abbrev afterAxiom := publishPoint before axiomPoint

theorem axiomStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before axiomPoint afterAxiom :=
  .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one ⟨_,checkFormer,.inl rfl⟩
    (fun _ bad => by cases bad) (fun _ bad => by cases bad)

private theorem newNamesAxiom : NewNames [.family block] (.point axiomPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (axiomPoint.index,axiomPoint.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [(0,ConLeche.natName),(1,ConLeche.natZeroName),(2,ConLeche.natSuccName),
    (3,ConLeche.natName.str "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesAxiom : Admits [.point axiomPoint,.family block] afterAxiom :=
  .point reachesFamily newNamesAxiom axiomStep.dispatch

/-- Nat.zero's typed availability realises the axiom in every prefix interpretation. -/
theorem axiomSequential (V : Type _) [ConLeche.SetTheory V] :
    Sequential V [.family block, .point axiomPoint] [] (fun _ _ => ConLeche.SetTheory.empty) := by
  change ∀ n E (m : ConLeche.Model.EnvModel V E),
    Interprets V [.family block] n E m (fun _ _ => ConLeche.SetTheory.empty) → _
  intro n E m interp
  let e : Entry := ⟨zeroCtor.toConstant,.ctor 0 0,0⟩
  have he : e ∈ block.entries := .tail _ (.head _)
  obtain ⟨ci,hit,_,len,ty,_⟩ := interp.2.2.1 block (.head _) e he
  have lookup : E.find? (n.constant 1) = some ci := hit
  have lev : ci.toConstantVal.levelParams = [] := List.length_eq_zero_iff.mp len
  have ctor := (m.const_ty _ ci lookup [] (by simp [lev])).2
  have membership : m.M (n.constant 1) [] ∈ˢ m.M (n.constant 0) [] := by
    rw [ty] at ctor
    exact ctor
  refine ⟨fun _ => m.M (n.constant 1) [],?_,trivial⟩
  intro ps vs _ np nv
  have par : ps = [] := List.length_eq_zero_iff.mp np
  have val : vs = [] := List.length_eq_zero_iff.mp nv
  subst ps; subst vs
  exact membership

/-! ## Covered histories for both witnesses -/

private theorem coveredPrefix (p : Point) (ordinary : p.name ∉ Reserved.protectedNames) :
    ∀ x ∈ [Declaration.point p, .family block], Covered x := by
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (ordinary pin).elim
  · exact .inr (.inr ⟨rfl,member,.head _,.inl rfl⟩)

/-! ## Proposed Challenge.lean statements -/

/-- Proposed trusted statement for the non-literal successor iota major witness. -/
theorem nonLiteralSuccessorIotaWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let major : Expr := .app S (.natLit 1)
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "predSuccOne",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) := by
  exact ⟨afterNL,⟨_,reachesNL⟩,block,rfl,by decide,by decide,by decide,
    coveredPrefix predNLPoint (by decide),fired,usesIotaSuccNL,reduceFiredNL⟩

open ConLeche.SetTheory ConLeche.SetModel in
theorem publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point axiomPoint, .family Core.Families.Example.Natural.block] := by
  apply chooseAfterFamily V _ _ []
  · intro q h; cases h
  · rfl
  · intro m valid
    let cv : ConLeche.ConstantVal := ⟨ConLeche.natZeroName,[],.const ConLeche.natName []⟩
    have mem : ConLeche.ConstantInfo.ctorInfo cv 0 0 ConLeche.natName ∈
        ConLeche.constantsOf (translate [.family Core.Families.Example.Natural.block]) := by decide
    exact ⟨m ConLeche.natZeroName [], (valid _ mem [] rfl).1⟩
theorem naturalAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let d : Point := ⟨4,.str .anonymous "n",0,N,.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      AxiomHypothesis V h.declarations := by
  exact ⟨afterAxiom,⟨_,reachesAxiom⟩,block,rfl,by decide,by decide,by decide,
    coveredPrefix axiomPoint (by decide),publicAxiomChoice V⟩

end VLean.TermAdmission.NaturalAxiomMajor
