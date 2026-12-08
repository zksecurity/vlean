import Proof.TermAdmission.PointStepLift
import Proof.Families.NaturalExample
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission.UserRecursive
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck)
open Core.Families.Example.Natural
  (N Z S L recType zType sType zeroBody succBody wrap blockAt memberAt succCtorAt certificateAt typeBoundsAt)
open CoreSoundness.IotaWitness (spine)

/-- A Nat-shaped family under a spelling that no reserved identity matches. -/
def root : ConLeche.Name := .str .anonymous "Peano"
abbrev block := blockAt root
abbrev member := memberAt root

abbrev roles := Reserved.roles (canonical [])
abbrev annotations := Reserved.annotations (canonical [])
abbrev before := published roles empty block

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  change e ∈ [_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem familyStep : FamilyStep roles annotations empty block before :=
  .directRecursive member (certificateAt root annotations empty roles) (by decide) (by decide) rfl
    (typeBoundsAt root)

theorem reachesFamily : Admits [.family block] before :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (unprotected e mem pin).elim) familyStep

def one : Level := .succ .zero
def R1 := Expr.const 3 [one]
def motive := Expr.lam N N
def pred := Expr.lam N (.lam N (.bvar 1))
def major := Expr.app S Z
def body := Expr.app (.app (.app (.app R1 motive) Z) pred) major

private theorem typedFormer : before.1.constType 0 0 (.sort L) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typedZero : before.1.constType 1 0 N 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem typedSucc : before.1.constType 2 0 (.pi N N) 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
private theorem typedRec : before.1.constType 3 1 recType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

private theorem fixedConst {i : Nat} {t : Expr} (hit : before.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check before.1 before.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

theorem checkFormer : Core.Check before.1 before.2 N (.sort L) := fixedConst typedFormer rfl rfl rfl
private theorem checkZero : Core.Check before.1 before.2 Z N := fixedConst typedZero rfl rfl rfl
private theorem checkSucc : Core.Check before.1 before.2 S (.pi N N) := fixedConst typedSucc rfl rfl rfl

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
    (fun _ => .shape_const _ 0 [] [] (spine 0 [] []) rfl (fun h => (h rfl).elim) (fun h => nomatch h))
    ⟨lc,rfl,by cases strict <;> simp⟩

private theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq before.1 before.2 N (.app motive x) true :=
  baseFull (.defeq_symm _ _ true true (motiveConversion lc true) ⟨rfl,lc,.inr rfl⟩)

/-- The successor minor's inferred type converts to the type the recursor expects. -/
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

private theorem checkMajor : Core.Check before.1 before.2 major N :=
  appCheck (Γ := before) (B := N) checkSucc checkZero rfl (by decide) ⟨rfl,rfl⟩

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

-- Iota for the successor equation, then four beta steps into the branch
-- and two into the successor minor.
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

/-! The declared type of pred is itself a recursor call. It eliminates S Z
into Sort 1 with the successor minor returning N, so checking the body
against it uses the successor equation. -/

def two : Level := .succ one
def typeMotive := Expr.lam N (.sort one)
def typeSucc := Expr.lam N (.lam (.sort one) N)
def typeCall := Expr.app (.app (.app (.app (.const 3 [two]) typeMotive) N) typeSucc) major

private theorem shapeN : Shape before.1 N :=
  .shape_const _ 0 [] [] (spine 0 [] []) rfl (fun h => (h rfl).elim) (fun h => nomatch h)

private theorem typeMotiveRed {x : Expr} (lc : x.lbr = 0) :
    Core.Red before.1 before.2 (.app typeMotive x) (.sort one) :=
  Recursive.beta lc (b := .sort one) (by decide) ⟨lc,rfl⟩

private theorem toTypeMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq before.1 before.2 (.sort one) (.app typeMotive x) true := by
  have forward : Core.DefEq before.1 before.2 (.app typeMotive x) (.sort one) true :=
    baseFull (.defeq_red _ _ _ true true false (typeMotiveRed lc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨lc,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,lc,.inr rfl⟩)

private theorem checkSortOne : Core.Check before.1 before.2 (.sort one) (.sort two) :=
  baseFull (.check_sort one ⟨rfl,rfl⟩)

private theorem checkTypeMotive : Core.Check before.1 before.2 typeMotive (instMotiveAt two) :=
  baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (.inst_skip _ _ _ rfl (by decide))
    checkFormer (.inl rfl) checkSortOne (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide))
    (by decide) ⟨rfl,rfl⟩)

private theorem checkTypeSucc :
    Core.Check before.1 before.2 typeSucc (.pi N (.pi (.sort one) (.sort L))) := by
  have inner : Core.Check before.1 before.2 (.lam (.sort one) N) (.pi (.sort one) (.sort L)) :=
    baseFull (.check_lam _ _ _ _ _ _ 0 two (by decide) (.inst_skip _ _ _ rfl (by decide))
      checkSortOne (.inl rfl) checkFormer
      (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  exact baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (.inst_skip _ _ _ rfl (by decide))
    checkFormer (.inl rfl) inner (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide))
    (by decide) ⟨rfl,rfl⟩)

/-- The type-valued successor minor's inferred type converts to the expected one. -/
private theorem typeSuccConversion :
    Core.DefEq before.1 before.2 (.pi N (.pi (.sort one) (.sort L)))
      (.pi N (.pi (.app typeMotive (.bvar 0)) (.app typeMotive (.app S (.bvar 1))))) true := by
  let x := Expr.fvar 0 N
  have inner : Core.DefEq before.1 before.2 (.pi (.sort one) (.sort L))
      (.pi (.app typeMotive x) (.app typeMotive (.app S x))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun _ => toTypeMotive rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toTypeMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)

theorem checkTypeCall : Core.Check before.1 before.2 typeCall (.app typeMotive major) := by
  have start : Core.Check before.1 before.2 (.const 3 [two]) (instRecTypeAt two) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl typedRec (recLevelsAt two) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before) (B := .pi zType (.pi sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    start checkTypeMotive rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check before.1 before.2 (.app (.app (.const 3 [two]) typeMotive) N)
      (.pi (.pi N (.pi (.app typeMotive (.bvar 0)) (.app typeMotive (.app S (.bvar 1)))))
        (.pi N (.app typeMotive (.bvar 0)))) :=
    applyMinor f checkFormer (toTypeMotive rfl) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check before.1 before.2 (.app (.app (.app (.const 3 [two]) typeMotive) N) typeSucc)
      (.pi N (.app typeMotive (.bvar 0))) :=
    applyMinor g checkTypeSucc typeSuccConversion (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  exact appCheck (Γ := before) (B := .app typeMotive (.bvar 0)) j checkMajor rfl (by decide) ⟨rfl,rfl⟩

/-- The declared type is a type: its inferred type beta-reduces to Sort 1. -/
theorem typeCallSort : HasSort before typeCall one :=
  ⟨_,checkTypeCall,.inr (typeMotiveRed rfl)⟩

private def typeRow : RecursorRows.Row :=
  ⟨3,2,0,1,[two],[],[typeMotive,N,typeSucc],[],[],major,major,[],[Z],wrap succBody,shiftedRhsAt two⟩

/-- Iota for the Peano successor equation at row `w`, whose prefix spine is `sp`.
The family facts sit under the pred slot in `afterPred`, alone in `before`. -/
local macro "succIota" w:term:max sp:term:max : tactic => `(tactic| (
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ $w
  · exact ⟨rfl,rfl,$sp,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 2 [] [Z]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,succCtorAt root,rfl,rfl,rfl,rfl,rfl⟩,rhsLevelsAt _,rfl⟩
  · left
    refine ⟨0,1,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,
      .inr ⟨member,.head _,succCtorAt root,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,succCtorAt root,.tail _ (.head _),rfl,rfl,rfl⟩,
      ?_,?_,?_,.pi_tail_nil _,.lp_succ _⟩
    · first | exact typedRec | exact .inl typedRec
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · first | exact .inl typedFormer | exact typedFormer
  · exact ⟨rfl,rfl⟩))

private theorem fireType :
    Core.Red before.1 before.2 typeCall (apps (shiftedRhsAt two) [typeMotive,N,typeSucc,Z]) := by
  succIota typeRow (spine 3 [two] [typeMotive,N,typeSucc,major])

/-- The successor equation, then four beta steps into the branch and two
into the type-valued successor minor. -/
theorem reduceType : Core.Red before.1 before.2 typeCall N :=
  baseFull (.red_trans _ _ _ fireType (Recursive.betaChainRow (k := 5) rfl rfl) ⟨rfl,rfl⟩)

/-- The body's inferred type beta-reduces to N, which the successor equation
reaches from the declared type. -/
theorem bodyConversion : Core.DefEq before.1 before.2 (.app motive major) typeCall false := by
  have back : Core.DefEq before.1 before.2 typeCall N false :=
    baseFull (.defeq_red _ _ _ false false false reduceType (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeN) ⟨rfl,rfl,.inl rfl⟩)
  have toCall : Core.DefEq before.1 before.2 N typeCall false :=
    baseFull (.defeq_symm _ _ false false back ⟨rfl,rfl,.inl rfl⟩)
  exact baseFull (.defeq_red _ _ _ false false true (Recursive.beta rfl (b := N) (by decide) ⟨rfl,rfl⟩)
    (fun _ => toCall) (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inl rfl⟩)

def predPoint : Point := ⟨4,.str .anonymous "pred",0,typeCall,.definition body⟩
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
    ⟨rfl,rfl,by decide⟩ one typeCallSort ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,.inr bodyConversion⟩
  · intro v bad; cases bad

private theorem newNames : NewNames [.family block] (.point predPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (predPoint.index,predPoint.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesPred : Admits [.point predPoint,.family block] afterPred :=
  .point reachesFamily newNames predStep.dispatch

private def row : RecursorRows.Row :=
  ⟨3,2,0,1,[one],[],[motive,Z,pred],[],[],major,major,[],[Z],wrap succBody,shiftedRhsAt one⟩

private theorem fire :
    Core.Red afterPred.1 afterPred.2 body (apps (shiftedRhsAt one) [motive,Z,pred,Z]) := by
  succIota row (spine 3 [one] [motive,Z,pred,major])

private theorem fireTypeAfter :
    Core.Red afterPred.1 afterPred.2 typeCall (apps (shiftedRhsAt two) [typeMotive,N,typeSucc,Z]) := by
  succIota typeRow (spine 3 [two] [typeMotive,N,typeSucc,major])

theorem reduceBody : Core.Red afterPred.1 afterPred.2 body Z :=
  baseFull (.red_trans _ _ _ fire (Recursive.betaChainRow (k := 5) rfl rfl) ⟨rfl,rfl⟩)

theorem reduceTypeAfter : Core.Red afterPred.1 afterPred.2 typeCall N :=
  baseFull (.red_trans _ _ _ fireTypeAfter (Recursive.betaChainRow (k := 5) rfl rfl) ⟨rfl,rfl⟩)

end VLean.TermAdmission.UserRecursive

namespace VLean.TermAdmission
open Core Core.Admission

/-- A Nat-shaped family under the unreserved name Peano passes direct
recursive admission from the empty history without authenticated names or
roles. A later definition applies its recursor at successor of zero with the
predecessor as successor minor, and the successor equation reduces it to zero.
Its declared type eliminates successor of zero into Sort 1, so admitting it
checks the body through the successor equation. -/
theorem userRecursiveWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) (.app S Z)
    let typeMotive : Expr := .lam N (.sort (.succ .zero))
    let typeSucc : Expr := .lam N (.lam (.sort (.succ .zero)) N)
    let type : Expr :=
      .app (.app (.app (.app (.const 3 [.succ (.succ .zero)]) typeMotive) N) typeSucc) (.app S Z)
    let d : Point := ⟨4,.str .anonymous "pred",0,type,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧ b.recursive = true ∧
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∧
      canonical h.declarations 0 = none ∧ Γ.1.natAddress 0 = false ∧
      Core.Red Γ.1 Γ.2 body Z ∧ Core.Red Γ.1 Γ.2 type N ∧ ∃ q, Γ.1.constValue d.index body q :=
  ⟨UserRecursive.afterPred,⟨_,UserRecursive.reachesPred⟩,_,rfl,rfl,UserRecursive.unprotected,
    by decide,rfl,UserRecursive.reduceBody,UserRecursive.reduceTypeAfter,⟨0,.inr ⟨rfl,rfl⟩⟩⟩

end VLean.TermAdmission
