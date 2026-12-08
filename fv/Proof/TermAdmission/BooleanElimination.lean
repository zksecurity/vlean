import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.Enumeration
import Proof.Families.ExampleTyping
import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission.BooleanElimination
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.SetTheory hiding empty
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck)
open Core.Families.Example.Enumeration (choice left right typeSort recTy rhs)

abbrev block := Core.Families.Example.Enumeration.exampleBlock true
abbrev member := Core.Families.Example.Enumeration.exampleMember true
abbrev rightCtor := Core.Families.Example.Enumeration.exampleRight true
open CoreSoundness.IotaWitness (spine)

abbrev before := published (Reserved.roles (canonical [])) empty block

def constMotive := Expr.lam choice choice
def callArgs : List Expr := [constMotive,right,left]
def recCall := apps (.const 3 [typeSort]) (callArgs ++ [right])

private theorem typedFormer : before.1.constType 0 0 (.sort typeSort) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typedLeft : before.1.constType 1 0 choice 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem typedRight : before.1.constType 2 0 choice 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

private theorem fixedConst {i : Nat} {t : Expr} (hit : before.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check before.1 before.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

theorem checkFormer : Core.Check before.1 before.2 choice (.sort typeSort) :=
  fixedConst typedFormer rfl rfl rfl

private theorem checkMotive : Core.Check before.1 before.2 constMotive (.pi choice (.sort typeSort)) :=
  baseFull (.check_lam _ _ _ _ _ _ 0 typeSort (by decide) (.inst_skip _ _ _ rfl (by decide))
    checkFormer (.inl rfl) checkFormer (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)) (by decide) ⟨rfl,rfl⟩)

private theorem motiveConversion {x : Expr} (lc : x.lbr = 0) (strict : Bool) :
    Core.DefEq before.1 before.2 (.app constMotive x) choice strict := by
  have red : Core.Red before.1 before.2 (.app constMotive x) choice :=
    Recursive.beta lc (b := choice) (by decide) ⟨lc,rfl⟩
  apply baseFull
  exact .defeq_red _ _ _ strict strict false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 0 [] [] (spine 0 [] []) rfl (fun h => (h rfl).elim) (fun h => nomatch h))
    ⟨lc,rfl,by cases strict <;> simp⟩

private def instantiatedMotive := Expr.pi choice (.sort typeSort)
private def instantiatedType := Expr.pi instantiatedMotive
  (.pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))

private theorem substMotive : LInstS (Expr.pi choice (.sort (.param 0))) [typeSort] instantiatedMotive :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))

private theorem substRec : LInstS recTy [typeSort] instantiatedType :=
  .linsts_pi _ _ _ _ _ rfl substMotive (.linsts_skip _ _ rfl rfl)

theorem checkCall : Core.Check before.1 before.2 recCall (.app constMotive right) := by
  have start : Core.Check before.1 before.2 (.const 3 [typeSort]) instantiatedType :=
    baseFull (.check_const 3 1 0 _ _ _ rfl (.inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩)
      substRec ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before) (B := .pi (.app (.bvar 0) left)
      (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))
    start checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have applyMinor {f x c B : Expr} (fn : Core.Check before.1 before.2 f (.pi (.app constMotive c) B))
      (typed : Core.Check before.1 before.2 x choice) (lc : c.lbr = 0)
      (inst : Inst B [x] 0 B) (cl : closedPair (.app f x) B) :
      Core.Check before.1 before.2 (.app f x) B :=
    baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ =>
      baseFull (.defeq_symm _ _ true true (motiveConversion lc true)
        ⟨rfl,lc,.inr rfl⟩)) inst cl)
  have g : Core.Check before.1 before.2 (.app (.app (.const 3 [typeSort]) constMotive) right)
      (.pi (.app constMotive right) (.pi choice (.app constMotive (.bvar 0)))) :=
    applyMinor f (fixedConst typedRight rfl rfl rfl) rfl (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have j : Core.Check before.1 before.2
      (.app (.app (.app (.const 3 [typeSort]) constMotive) right) left)
      (.pi choice (.app constMotive (.bvar 0))) :=
    applyMinor g (fixedConst typedLeft rfl rfl rfl) rfl (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  exact appCheck (Γ := before) (B := .app constMotive (.bvar 0)) j
    (fixedConst typedRight rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩

theorem callTypeConversion : Converts before (.app constMotive right) choice :=
  .inr (motiveConversion rfl false)

def selectPoint : Point := ⟨4,.str .anonymous "select",0,choice,.definition recCall⟩
abbrev afterCall := publishPoint before selectPoint

private def instantiatedRhs := Expr.lam instantiatedMotive
  (.lam (.app (.bvar 0) left) (.lam (.app (.bvar 1) right) (.bvar 0)))

private def row : RecursorRows.Row :=
  ⟨3,2,0,1,[typeSort],[],callArgs,[],[],right,right,[],[],rhs 0,instantiatedRhs⟩

private theorem fire :
    Core.Red afterCall.1 afterCall.2 recCall (apps instantiatedRhs callArgs) := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨rfl,rfl,spine _ _ _,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 2 [] []
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,rightCtor,rfl,rfl,rfl,rfl,rfl⟩,
      .linsts_lam _ _ _ _ _ rfl substMotive (.linsts_skip _ _ rfl rfl),rfl⟩
  · left
    refine ⟨0,1,2,0,0,0,recTy,.app (.bvar 3) (.bvar 0),.sort typeSort,typeSort,
      .inr ⟨member,.head _,rightCtor,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,rightCtor,.tail _ (.head _),rfl,rfl,rfl⟩,
      .inl (.inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩),?_,.inl typedFormer,
      .pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem reduceCall : Core.Red afterCall.1 afterCall.2 recCall left :=
  baseFull (.red_trans _ _ _ fire (Recursive.betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩)

private theorem freshFour : Fresh before 4 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem selectStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before selectPoint afterCall := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ typeSort ⟨_,checkFormer,.inl rfl⟩ ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkCall,callTypeConversion⟩
  · intro v bad; cases bad

theorem reachesBool : Admits [.family block] before :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun _ _ _ => by decide)
    (Core.Families.Example.Enumeration.exampleDirectAdmission true _ _ _)

theorem reachesSelect : Admits [.point selectPoint,.family block] afterCall := by
  apply Admits.point reachesBool _ selectStep.dispatch
  intro c hc d hd old ho
  obtain rfl : c = (selectPoint.index,selectPoint.name) := List.mem_singleton.mp hc
  obtain rfl : d = .family block := List.mem_singleton.mp hd
  change old ∈ [(0,ConLeche.boolName),(1,ConLeche.boolFalseName),
    (2,ConLeche.boolTrueName),(3,ConLeche.boolName.str "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

end VLean.TermAdmission.BooleanElimination
