import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.Enumeration
import Proof.Families.ExampleTyping
import Proof.TermAdmission.Semantics
import Proof.TermAdmission.PublicAxiomMajors

set_option autoImplicit false
namespace VLean.TermAdmission.Enumeration
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.SetTheory hiding empty
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck)
open Core.Families.Example.Enumeration (block member leftCtor rightCtor choice left right typeSort recTy rhs)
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

def axialPoint : Point := ⟨4,.str .anonymous "picked",0,choice,.axiomDecl⟩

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

theorem axiomStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before axialPoint (publishPoint before axialPoint) :=
  .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ typeSort ⟨_,checkFormer,.inl rfl⟩
    (fun _ bad => by cases bad) (fun _ bad => by cases bad)

theorem familyAxiomSequential (V : Type _) [ConLeche.SetTheory V] :
    Sequential V [.family block,.point axialPoint] [] (fun _ _ => ConLeche.SetTheory.empty) := by
  change ∀ n E (m : ConLeche.Model.EnvModel V E),
    Interprets V [.family block] n E m (fun _ _ => ConLeche.SetTheory.empty) → _
  intro n E m interp
  let e : Entry := ⟨leftCtor.toConstant,.ctor 0 0,0⟩
  have he : e ∈ block.entries := .tail _ (.head _)
  obtain ⟨ci,hit,nd,len,ty,_⟩ := interp.2.2.1 block (.head _) e he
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


private theorem newNames (p : Point) (h : p.name = .str .anonymous "select" ∨
    p.name = .str .anonymous "picked") : NewNames [.family block] (.point p) := by
  intro c hc prev hp old ho
  obtain rfl : c = (p.index,p.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [(0,.str .anonymous "Choice"),(1,.str (.str .anonymous "Choice") "left"),
    (2,.str (.str .anonymous "Choice") "right"),(3,.str (.str .anonymous "Choice") "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases h with name | name <;> rw [name] <;> rcases ho with rfl | rfl | rfl | rfl <;> (dsimp only [Prod.snd]; decide)

theorem reachesSelect : Admits [.point selectPoint,.family block] afterCall :=
  .point reachesChoice (newNames _ (.inl rfl)) selectStep.dispatch

theorem reachesAxiom : Admits [.point axialPoint,.family block] (publishPoint before axialPoint) :=
  .point reachesChoice (newNames _ (.inr rfl)) axiomStep.dispatch

theorem covered (p : Point) (ordinary : p.name ∉ Reserved.protectedNames) :
    ∀ x ∈ [.point p,.family block], Covered x := by
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (ordinary pin).elim
  · exact .inl unprotected

open ConLeche.SetTheory ConLeche.SetModel in
theorem publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point axialPoint, .family Core.Families.Example.Enumeration.block] := by
  apply chooseAfterFamily V _ _ []
  · intro q h; cases h
  · rfl
  · intro m valid
    let cv : ConLeche.ConstantVal := ⟨.str (.str .anonymous "Choice") "left",[],
      .const (.str .anonymous "Choice") []⟩
    have mem : ConLeche.ConstantInfo.ctorInfo cv 0 0 (.str .anonymous "Choice") ∈
        ConLeche.constantsOf (translate [.family Core.Families.Example.Enumeration.block]) := by decide
    exact ⟨m cv.name [], (valid _ mem [] rfl).1⟩
end VLean.TermAdmission.Enumeration

namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness
open Enumeration (afterCall reachesSelect reachesAxiom reduceCall)

/-- A closed recursor application is checked in a definition and selects
the opposite constructor from its major premise. -/
theorem familyEliminationWitness :
    let choice : Expr := .const 0 []
    let left : Expr := .const 1 []
    let right : Expr := .const 2 []
    let motive : Expr := .lam choice choice
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) right) left) right
    let d : Point := ⟨4,.str .anonymous "select",0,choice,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body left ∧ ∃ q, Γ.1.constValue d.index body q := by
  exact ⟨afterCall,⟨_,reachesSelect⟩,_,rfl,Enumeration.covered _ (by decide),reduceCall,
    ⟨0,.inr ⟨rfl,rfl⟩⟩⟩

/-- A constructor interprets a subsequent axiom of its family's type in
every interpretation of the prefix. -/
theorem familyAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let d : Point := ⟨4,.str .anonymous "picked",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations := by
  exact ⟨_,⟨_,reachesAxiom⟩,_,rfl,Enumeration.covered _ (by decide),Enumeration.publicAxiomChoice V⟩

end VLean.TermAdmission
