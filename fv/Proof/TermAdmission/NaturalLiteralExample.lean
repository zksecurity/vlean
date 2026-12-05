import Proof.Families.NaturalExample
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission.NaturalLiteral
open Core Core.Admission Core.Families CoreSoundness
open Core.Arithmetic Core.Primitive
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck)
open Core.Families.Example.Natural
  (N Z S L recType zType sType succBody wrap block member succCtor certificate typeBounds)
open CoreSoundness.IotaWitness (spine)

/-! ## Literal laws

The Nat columns at the slots of the reserved block: the former at 0 and its
constructors at 1 and 2. Any environment carrying them types literals at N
and has the zero, successor and packing reductions. -/

structure NatColumns (s : Environment) : Prop where
  former : s.natAddress 0 = true
  formerType : s.constType 0 0 (.sort L) 0
  zero : s.natCtorAddress 1 = some false
  zeroType : s.constType 1 0 N 0
  succ : s.natCtorAddress 2 = some true
  succType : s.constType 2 0 (.pi N N) 0

def zeroLiteral : Literal := ⟨[],by decide⟩
def oneLiteral : Literal := ⟨[1],by decide⟩
def twoLiteral : Literal := ⟨[2],by decide⟩

theorem boundedTwo : natBounded 2 := by unfold natBounded; decide
theorem boundedOne : natBounded 1 := by unfold natBounded; decide

section Laws
variable {s : Environment} {ds : RecursorRows.Declarations}

theorem NatColumns.slots (h : NatColumns s) : NatSlots s :=
  ⟨⟨1,0,_,h.zero,h.zeroType⟩,⟨2,0,_,h.succ,h.succType⟩⟩

theorem checkLiteral (h : NatColumns s) (n : Nat) (bounded : natBounded n) :
    Core.Check s ds (.natLit n) N :=
  baseFull (.check_nat n 0 0 _ bounded h.former h.formerType h.slots ⟨rfl,rfl⟩)

theorem inferLiteral (h : NatColumns s) (n : Nat) (bounded : natBounded n) :
    Core.Infer s ds (.natLit n) N :=
  baseFull (.infer_nat n 0 0 _ bounded h.former h.formerType h.slots ⟨rfl,rfl⟩)

theorem zeroLaw (h : NatColumns s) : Core.Red s ds (.natLit 0) Z :=
  baseFull (.red_nat_zero zeroLiteral 1 0 _ rfl h.zero h.zeroType ⟨rfl,rfl⟩)

private theorem sumOne : NatAdd zeroLiteral.digits oneLiteral.digits oneLiteral.digits 1 false :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

private theorem sumTwo : NatAdd oneLiteral.digits oneLiteral.digits twoLiteral.digits 1 false :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

theorem succLawOne (h : NatColumns s) : Core.Red s ds (.natLit 1) (.app S (.natLit 0)) :=
  baseFull (.red_nat_succ oneLiteral zeroLiteral oneLiteral 2 0 _ boundedOne rfl rfl (by decide)
    sumOne h.succ h.succType ⟨rfl,rfl⟩)

theorem succLawTwo (h : NatColumns s) : Core.Red s ds (.natLit 2) (.app S (.natLit 1)) :=
  baseFull (.red_nat_succ twoLiteral oneLiteral oneLiteral 2 0 _ boundedTwo rfl rfl (by decide)
    sumTwo h.succ h.succType ⟨rfl,rfl⟩)

/-- Packing: the successor of the literal 1 is the literal 2, reading neither operand. -/
theorem packTwo (h : NatColumns s) : Core.Red s ds (.app S (.natLit 1)) (.natLit 2) :=
  baseFull (.red_nat_succ_lit twoLiteral oneLiteral oneLiteral 2 0 _ (.natLit 1) (.natLit 1)
    boundedTwo false (fun h => nomatch h) (fun _ => rfl) false (fun h => nomatch h) (fun _ => rfl)
    rfl rfl (by decide) sumTwo h.succ h.succType ⟨1,0,_,h.zero,h.zeroType⟩ ⟨rfl,rfl⟩)

/-- Packing at zero: the successor of the literal 0 is the literal 1. -/
theorem packOne (h : NatColumns s) : Core.Red s ds (.app S (.natLit 0)) (.natLit 1) :=
  baseFull (.red_nat_succ_lit oneLiteral zeroLiteral oneLiteral 2 0 _ (.natLit 0) (.natLit 0)
    boundedOne false (fun h => nomatch h) (fun _ => rfl) false (fun h => nomatch h) (fun _ => rfl)
    rfl rfl (by decide) sumOne h.succ h.succType ⟨1,0,_,h.zero,h.zeroType⟩ ⟨rfl,rfl⟩)

end Laws

/-! ## The reserved Nat block from the empty history -/

abbrev roles := Reserved.roles (canonical [])
abbrev annotations := Reserved.annotations (canonical [])
abbrev before := published roles empty block

theorem familyStep : FamilyStep roles annotations empty block before :=
  .directRecursive member (certificate annotations empty roles) (by decide) (by decide) rfl typeBounds

theorem reachesFamily : Admits [.family block] before := by
  have matched : Reserved.blockMatches (canonical []) block = true := by decide
  exact .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) (fun _ _ _ => matched) familyStep

private theorem typedFormer : before.1.constType 0 0 (.sort L) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typedZero : before.1.constType 1 0 N 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem typedSucc : before.1.constType 2 0 (.pi N N) 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
private theorem typedRec : before.1.constType 3 1 recType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

theorem columnsBefore : NatColumns before.1 :=
  ⟨by decide,typedFormer,by decide,typedZero,by decide,typedSucc⟩

theorem succClass : before.1.natOpClass 2 = 15 := by decide

private theorem fixedConst {i : Nat} {t : Expr} (hit : before.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check before.1 before.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

theorem checkFormer : Core.Check before.1 before.2 N (.sort L) := fixedConst typedFormer rfl rfl rfl
private theorem checkZero : Core.Check before.1 before.2 Z N := fixedConst typedZero rfl rfl rfl

/-! ## A definition by Nat.rec on the literal 2

`Nat.rec.{1} (fun _ => N) Z (fun n _ => n) 2 : N`, which returns the predecessor. -/

def one : Level := .succ .zero
def R1 := Expr.const 3 [one]
def motive := Expr.lam N N
def pred := Expr.lam N (.lam N (.bvar 1))
def major := Expr.natLit 2
def body := Expr.app (.app (.app (.app R1 motive) Z) pred) major

private theorem shapeN : Shape before.1 N :=
  .shape_const _ 0 [] [] (spine 0 [] []) rfl (fun h => (h (by decide)).elim) (fun h => nomatch h)

private theorem checkMotive : Core.Check before.1 before.2 motive (.pi N (.sort L)) :=
  baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (.inst_skip _ _ _ rfl (by decide))
    checkFormer (.inl rfl) checkFormer (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide))
    (by decide) ⟨rfl,rfl⟩)

private theorem checkPred : Core.Check before.1 before.2 pred (.pi N (.pi N N)) := by
  have inner : Core.Check before.1 before.2 (.lam N (.fvar 0 N)) (.pi N N) :=
    baseFull (.check_lam _ _ _ _ _ _ 1 L (by decide) (.inst_skip _ _ _ rfl (by decide))
      checkFormer (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
      (.abs_skip _ _ _ _ (.snoc [] 1 _ (.nil 2)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  exact baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (plugCorrect _ rfl _ 0 (by decide))
    checkFormer (.inl rfl) inner (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide))
    (by decide) ⟨rfl,rfl⟩)

private theorem motiveConversion {x : Expr} (lc : x.lbr = 0) (strict : Bool) :
    Core.DefEq before.1 before.2 (.app motive x) N strict := by
  have red : Core.Red before.1 before.2 (.app motive x) N :=
    Recursive.beta lc (b := N) (by decide) ⟨lc,rfl⟩
  apply baseFull
  exact .defeq_red _ _ _ strict strict false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeN) ⟨lc,rfl,by cases strict <;> simp⟩

private theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq before.1 before.2 N (.app motive x) true :=
  baseFull (.defeq_symm _ _ true true (motiveConversion lc true) ⟨rfl,lc,.inr rfl⟩)

private theorem predConversion :
    Core.DefEq before.1 before.2 (.pi N (.pi N N))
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

private def instMotiveAt (l : Level) := Expr.pi N (.sort l)
private def instRecTypeAt (l : Level) := Expr.pi (instMotiveAt l) (.pi zType (.pi sType
  (.pi N (.app (.bvar 3) (.bvar 0)))))

private theorem levelAt (l : Level) : LInstLS (.param 0) [l] l :=
  .linstls_param 0 _ _ (.lget_last [] _ _ rfl)

private theorem motiveLevelsAt (l : Level) :
    LInstS (.pi N (.sort (.param 0))) [l] (instMotiveAt l) :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) (.linsts_sort _ _ _ rfl (levelAt l))

private theorem recLevelsAt (l : Level) : LInstS recType [l] (instRecTypeAt l) :=
  .linsts_pi _ _ _ _ _ rfl (motiveLevelsAt l) (.linsts_skip _ _ rfl rfl)

private theorem applyMinor {f x A A' B : Expr} (fn : Core.Check before.1 before.2 f (.pi A B))
    (typed : Core.Check before.1 before.2 x A') (conv : Core.DefEq before.1 before.2 A' A true)
    (inst : Inst B [x] 0 B) (cl : closedPair (.app f x) B) :
    Core.Check before.1 before.2 (.app f x) B :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ => conv) inst cl)

theorem checkMajor : Core.Check before.1 before.2 major N :=
  checkLiteral columnsBefore 2 boundedTwo

theorem checkBody : Core.Check before.1 before.2 body (.app motive major) := by
  have start : Core.Check before.1 before.2 R1 (instRecTypeAt one) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl typedRec (recLevelsAt one) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before) (B := .pi zType (.pi sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    start checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check before.1 before.2 (.app (.app R1 motive) Z)
      (.pi (.pi N (.pi (.app motive (.bvar 0)) (.app motive (.app S (.bvar 1)))))
        (.pi N (.app motive (.bvar 0)))) :=
    applyMinor f checkZero (toMotive rfl) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check before.1 before.2 (.app (.app (.app R1 motive) Z) pred)
      (.pi N (.app motive (.bvar 0))) :=
    applyMinor g checkPred predConversion (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  exact appCheck (Γ := before) (B := .app motive (.bvar 0)) j checkMajor rfl (by decide) ⟨rfl,rfl⟩

def predPoint : Point := ⟨4,.str .anonymous "predTwo",0,N,.definition body⟩
abbrev afterPred := publishPoint before predPoint

private theorem freshFour : Fresh before 4 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem predStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before predPoint afterPred := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one ⟨_,checkFormer,.inl rfl⟩ ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,.inr (motiveConversion rfl false)⟩
  · intro v bad; cases bad

private theorem newNames : NewNames [.family block] (.point predPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (predPoint.index,predPoint.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesPred : Admits [.point predPoint,.family block] afterPred :=
  .point reachesFamily newNames predStep

/-! ## Reduction after admission -/

theorem columnsAfter : NatColumns afterPred.1 :=
  ⟨columnsBefore.former,.inl typedFormer,columnsBefore.zero,.inl typedZero,columnsBefore.succ,
    .inl typedSucc⟩

theorem succClassAfter : afterPred.1.natOpClass 2 = 15 := succClass

private def shiftedRhsAt (l : Level) := Expr.lam (instMotiveAt l) (.lam zType (.lam sType
  (.lam N (.app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.app (.const 3 [l]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))

private theorem rhsLevelsAt (l : Level) : LInstS (wrap succBody) [l] (shiftedRhsAt l) := by
  have head : LInstS (.const 3 [.param 0]) [l] (.const 3 [l]) :=
    .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (levelAt l))
  have call := Core.LInstS.linsts_app _ _ _ _ _ rfl (.linsts_app _ _ _ _ _ rfl
    (.linsts_app _ _ _ _ _ rfl (.linsts_app _ _ _ _ _ rfl head (.linsts_skip (.bvar 3) _ rfl rfl))
      (.linsts_skip (.bvar 2) _ rfl rfl)) (.linsts_skip (.bvar 1) _ rfl rfl))
    (.linsts_skip (.bvar 0) [l] rfl rfl)
  exact .linsts_lam _ _ _ _ _ rfl (motiveLevelsAt l)
    (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_lam _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
          (.linsts_app _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) call))))

/-- The literal major 2 unpacks to `S 1`; the successor rule fires on it. -/
private def row : RecursorRows.Row :=
  ⟨3,2,0,1,[one],[],[motive,Z,pred],[],[],major,.app S (.natLit 1),[],[.natLit 1],
    wrap succBody,shiftedRhsAt one⟩

/-- The branch the successor equation produces before any beta step. -/
def fired : Expr := apps (shiftedRhsAt one) [motive,Z,pred,.natLit 1]

private theorem iotaRow :
    Recursive.IotaStep afterPred.1 afterPred.2 (Recursive.Full afterPred.1 afterPred.2) .succ body fired := by
  apply Recursive.IotaStep.red_iota_succ _ _ (.natLit 2) row
  · exact ⟨rfl,rfl,spine 3 [one] [motive,Z,pred,major],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inr (succLawTwo columnsAfter)
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact succClassAfter
  · exact baseFull (.nat_safe_red _ _ (packTwo columnsAfter) ⟨rfl,rfl⟩)
  · exact spine 2 [] [.natLit 1]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,succCtor,rfl,rfl,rfl,rfl,rfl⟩,rhsLevelsAt _,rfl⟩
  · left
    refine ⟨0,1,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,
      .inr ⟨member,.head _,succCtor,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,succCtor,.tail _ (.head _),rfl,rfl,rfl⟩,
      .inl typedRec,?_,.inl typedFormer,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

/-- The root row of the step is the successor iota rule. -/
theorem usesIotaSucc : Recursive.UsesIota afterPred.1 afterPred.2 .succ body fired :=
  ⟨_,iotaRow,fun _ h => h⟩

/-- The successor equation, then four beta steps into the branch and two
into the predecessor minor, which returns the literal 1. -/
theorem reduceFired : Core.Red afterPred.1 afterPred.2 fired (.natLit 1) :=
  Recursive.betaChainRow (k := 5) rfl rfl

end VLean.TermAdmission.NaturalLiteral
