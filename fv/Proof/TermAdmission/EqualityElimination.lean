import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.ReservedEquality
import Proof.Families.ExampleTyping
import Proof.CoreSoundness.IotaWitness
import Proof.TermAdmission.Semantics

/- A theorem after canonical Eq whose proof eliminates Eq.refl with Eq.rec.
Its body reduces to Eq.refl by the K rule. Slots: 0 Eq, 1 Eq.refl, 2 Eq.rec,
3 the theorem. -/
set_option autoImplicit false
namespace VLean.TermAdmission.EqualityElimination
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck agrees bind bindCorrect)
open Core.Families.Example.Equality (block member constructor recursorType constructorType formerType rhs)
open CoreSoundness.IotaWitness (spine)

def one := Level.succ .zero
def prop := Expr.sort .zero
/-- `∀ p : Prop, p`, a closed proposition. -/
def point := Expr.pi prop (.bvar 0)
def eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
def reflE (α a : Expr) := Expr.app (.app (.const 1 [one]) α) a
/-- `Eq.{1} Prop point point` -/
def statement := eqE prop point point
/-- `Eq.refl.{1} Prop point` -/
def proof := reflE prop point
/-- `fun (b : Prop) (_ : Eq.{1} Prop point b) => statement` -/
def motive := Expr.lam prop (.lam (eqE prop point (.bvar 0)) statement)
/-- `Eq.rec.{0,1} Prop point motive proof point proof` -/
def body := Expr.app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) proof

def eqPoint : Point := ⟨3,.str .anonymous "eqK",0,statement,.theoremDecl body⟩

abbrev before := published (Reserved.roles (canonical [])) empty block
abbrev after := publishPoint before eqPoint

local macro "level_sub" : tactic => `(tactic|
  first | exact .linstls_param _ _ _ (.lget_last [] _ 0 rfl)
        | exact .linstls_param _ _ _ (.lget_last [_] _ 1 rfl)
        | exact .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ 0 rfl)))
local syntax "univ_sub" : tactic
local macro_rules | `(tactic| univ_sub) => `(tactic|
  first | exact .linsts_skip _ _ rfl rfl
        | exact .linsts_sort _ _ _ rfl (by level_sub)
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by level_sub))
        | apply LInstS.linsts_app <;> first | rfl | univ_sub
        | apply LInstS.linsts_pi <;> first | rfl | univ_sub
        | apply LInstS.linsts_lam <;> first | rfl | univ_sub)

def motiveTy (u v : Level) := Expr.pi (.bvar 1)
  (.pi (.app (.app (.app (.const 0 [u]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort v))
def minorTy (u : Level) := Expr.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const 1 [u]) (.bvar 2)) (.bvar 1))
def recInst := Expr.pi (.sort one) (.pi (.bvar 0) (.pi (motiveTy one .zero) (.pi (minorTy one)
  (.pi (.bvar 3) (.pi (.app (.app (.app (.const 0 [one]) (.bvar 4)) (.bvar 3)) (.bvar 0))
    (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))
def rhsInst := Expr.lam (.sort one) (.lam (.bvar 0) (.lam (motiveTy one .zero) (.lam (minorTy one) (.bvar 0))))
def formerInst := Expr.pi (.sort one) (.pi (.bvar 0) (.pi (.bvar 1) prop))
def ctorInst := Expr.pi (.sort one) (.pi (.bvar 0) (eqE (.bvar 1) (.bvar 0) (.bvar 0)))

theorem substRec : LInstS recursorType [.zero,one] recInst := by univ_sub
theorem substRhs : LInstS rhs [.zero,one] rhsInst := by univ_sub
theorem substFormer : LInstS formerType [one] formerInst := by univ_sub
theorem substCtor : LInstS constructorType [one] ctorInst := by univ_sub

/-! Typing in the context after Eq. -/

theorem typedFormer : before.1.constType 0 1 formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem typedCtor : before.1.constType 1 1 constructorType 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem typedRec : before.1.constType 2 2 recursorType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem lamCheck {Γ : Families.Context} {D b T : Expr} {d : Nat} {l : Level}
    (dom : Core.Check Γ.1 Γ.2 D (.sort l))
    (opened : Core.Check Γ.1 Γ.2 (plug [.fvar d D] 0 b) T)
    (fresh : (Expr.lam D b).fvb ≤ d) (closed : closedPair (.lam D b) (.pi D (bind d 0 T)))
    (scope : agrees d D T) (bound : (bind d 0 T).fvb ≤ d) :
    Core.Check Γ.1 Γ.2 (.lam D b) (.pi D (bind d 0 T)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ _ fresh (plugCorrect _ rfl _ _
    (by have h := closed.1; change max D.lbr (b.lbr-1) = 0 at h; simp; omega))
    dom (.inl rfl) opened (bindCorrect _ _ _ _ scope) bound closed)

section
variable {Γ : Families.Context}

theorem checkProp : Core.Check Γ.1 Γ.2 prop (.sort one) := baseFull (.check_sort _ ⟨rfl,rfl⟩)

theorem checkPoint : Core.Check Γ.1 Γ.2 point prop :=
  piCheck (Γ := Γ) (A := prop) (B := .bvar 0) checkProp
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.limax_zero_r _) rfl

theorem checkEq {x y : Expr} (former : Core.Check Γ.1 Γ.2 (.const 0 [one]) formerInst)
    (cx : Core.Check Γ.1 Γ.2 x prop) (cy : Core.Check Γ.1 Γ.2 y prop)
    (sx : x.lbr = 0) (sy : y.lbr = 0) : Core.Check Γ.1 Γ.2 (eqE prop x y) prop := by
  have h := appCheck (Γ := Γ) (B := .pi (.bvar 0) (.pi (.bvar 1) prop)) former checkProp rfl (by decide) ⟨rfl,rfl⟩
  have hx := appCheck (Γ := Γ) (A := prop) (B := .pi prop prop) h cx sx (by decide)
    ⟨by change max 0 x.lbr = 0; simp [sx],rfl⟩
  exact appCheck (Γ := Γ) (A := prop) (B := prop) hx cy sy (by decide)
    ⟨by change max (max 0 x.lbr) y.lbr = 0; simp [sx,sy],rfl⟩

theorem checkRefl (ctor : Core.Check Γ.1 Γ.2 (.const 1 [one]) ctorInst) :
    Core.Check Γ.1 Γ.2 proof statement := by
  have h := appCheck (Γ := Γ) (B := .pi (.bvar 0) (eqE (.bvar 1) (.bvar 0) (.bvar 0))) ctor checkProp
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := prop) (B := eqE prop (.bvar 0) (.bvar 0)) h checkPoint rfl (by decide) ⟨rfl,rfl⟩

theorem motiveReduces : Core.Red Γ.1 Γ.2 (.app (.app motive point) proof) statement :=
  Recursive.betaChainRow (k := 1) rfl rfl

theorem motiveConversion (strict : Bool) (elim : Γ.1.eliminator 0 = false)
    (op : Γ.1.natOpClass 0 = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app motive point) proof) statement strict := by
  apply baseFull
  exact .defeq_red _ _ _ strict strict false motiveReduces (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 0 [one] [prop,point,point] (spine 0 [one] [prop,point,point]) elim
      (fun h => (h op).elim) (fun h => by rw [op] at h; exact nomatch h))
    ⟨rfl,rfl,by cases strict <;> simp⟩

theorem inferProof (ctor : Γ.1.constType 1 1 constructorType 0) : Core.Infer Γ.1 Γ.2 proof statement := by
  have head : Core.Infer Γ.1 Γ.2 (.const 1 [one]) ctorInst :=
    baseFull (.infer_const _ _ _ _ _ _ rfl ctor substCtor ⟨rfl,rfl⟩)
  have h := appInfer (Γ := Γ) (x := prop) (B := .pi (.bvar 0) (eqE (.bvar 1) (.bvar 0) (.bvar 0)))
    head rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := Γ) (x := point) (A := prop) (B := eqE prop (.bvar 0) (.bvar 0)) h rfl (by decide) ⟨rfl,rfl⟩

theorem inferStatement (former : Γ.1.constType 0 1 formerType 0) :
    Core.Infer Γ.1 Γ.2 statement prop := by
  have head : Core.Infer Γ.1 Γ.2 (.const 0 [one]) formerInst :=
    baseFull (.infer_const _ _ _ _ _ _ rfl former substFormer ⟨rfl,rfl⟩)
  have h := appInfer (Γ := Γ) (x := prop) (B := .pi (.bvar 0) (.pi (.bvar 1) prop)) head rfl (by decide) ⟨rfl,rfl⟩
  have g := appInfer (Γ := Γ) (x := point) (A := prop) (B := .pi prop prop) h rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := Γ) (x := point) (A := prop) (B := prop) g rfl (by decide) ⟨rfl,rfl⟩

end

section
variable {Γ : Families.Context}

theorem formerAt (former : Γ.1.constType 0 1 formerType 0) :
    Core.Check Γ.1 Γ.2 (.const 0 [one]) formerInst :=
  baseFull (.check_const _ _ _ _ _ _ rfl former substFormer ⟨rfl,rfl⟩)
theorem ctorAt (ctor : Γ.1.constType 1 1 constructorType 0) :
    Core.Check Γ.1 Γ.2 (.const 1 [one]) ctorInst :=
  baseFull (.check_const _ _ _ _ _ _ rfl ctor substCtor ⟨rfl,rfl⟩)

theorem checkStatementAt (former : Γ.1.constType 0 1 formerType 0) : Core.Check Γ.1 Γ.2 statement prop :=
  checkEq (formerAt former) checkPoint checkPoint rfl rfl

theorem checkMotiveAt (former : Γ.1.constType 0 1 formerType 0) :
    Core.Check Γ.1 Γ.2 motive (.pi prop (.pi (eqE prop point (.bvar 0)) prop)) := by
  have inner : Core.Check Γ.1 Γ.2 (.lam (eqE prop point (.fvar 0 prop)) statement)
      (.pi (eqE prop point (.fvar 0 prop)) prop) :=
    lamCheck (d := 1) (b := statement) (T := prop) (checkEq (formerAt former) checkPoint (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl)
      (checkStatementAt former) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (d := 0) (b := .lam (eqE prop point (.bvar 0)) statement)
    (T := .pi (eqE prop point (.fvar 0 prop)) prop) checkProp inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,eqE,point,prop]) (by decide)

/-- `Eq.rec.{0,1} Prop point motive proof point`, awaiting its major premise. -/
def elimPrefix := Expr.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point

/-- Every argument of Eq.rec before the major premise checks in any context
publishing the three Eq constants at their slots. -/
theorem checkPrefix (former : Γ.1.constType 0 1 formerType 0) (ctor : Γ.1.constType 1 1 constructorType 0)
    (recursor : Γ.1.constType 2 2 recursorType 0) (elim : Γ.1.eliminator 0 = false)
    (op : Γ.1.natOpClass 0 = 0) :
    Core.Check Γ.1 Γ.2 elimPrefix (.pi (eqE prop point point) (.app (.app motive point) (.bvar 0))) := by
  have start : Core.Check Γ.1 Γ.2 (.const 2 [.zero,one]) recInst :=
    baseFull (.check_const _ _ _ _ _ _ rfl recursor substRec ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := Γ) (A := .sort one) (B := .pi (.bvar 0) (.pi (motiveTy one .zero) (.pi (minorTy one)
      (.pi (.bvar 3) (.pi (.app (.app (.app (.const 0 [one]) (.bvar 4)) (.bvar 3)) (.bvar 0))
        (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))
    start checkProp rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := Γ) (A := prop) (B := .pi (.pi prop (.pi (eqE prop (.bvar 1) (.bvar 0)) (.sort .zero)))
      (.pi (.app (.app (.bvar 0) (.bvar 1)) (reflE prop (.bvar 1)))
      (.pi prop (.pi (eqE prop (.bvar 3) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))
    f₁ checkPoint rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := Γ) (A := .pi prop (.pi (eqE prop point (.bvar 0)) prop))
      (B := .pi (.app (.app (.bvar 0) point) proof)
      (.pi prop (.pi (eqE prop point (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))
    f₂ (checkMotiveAt former) rfl (by decide) ⟨rfl,rfl⟩
  have f₄ : Core.Check Γ.1 Γ.2 (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof)
      (.pi prop (.pi (eqE prop point (.bvar 0)) (.app (.app motive (.bvar 1)) (.bvar 0)))) :=
    baseFull (.check_app _ _ _ _ _ _ _ f₃ (.inl rfl) (checkRefl (ctorAt ctor))
      (fun _ => baseFull (.defeq_symm _ _ true true (motiveConversion true elim op) ⟨rfl,rfl,.inr rfl⟩))
      (plugCorrect _ rfl _ _ (by decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := Γ) (A := prop)
      (B := .pi (eqE prop point (.bvar 0)) (.app (.app motive (.bvar 1)) (.bvar 0)))
    f₄ checkPoint rfl (by decide) ⟨rfl,rfl⟩

end

theorem checkStatement : Core.Check before.1 before.2 statement prop := checkStatementAt typedFormer

theorem checkBody : Core.Check before.1 before.2 body (.app (.app motive point) proof) :=
  appCheck (Γ := before) (A := statement) (B := .app (.app motive point) (.bvar 0))
    (checkPrefix typedFormer typedCtor typedRec rfl rfl) (checkRefl (ctorAt typedCtor)) rfl (by decide) ⟨rfl,rfl⟩

theorem bodyConversion : Converts before (.app (.app motive point) proof) statement :=
  .inr (motiveConversion false rfl rfl)

/-! Admission of the theorem. -/

theorem freshThree : Fresh before 3 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> cases eq

theorem eqStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before eqPoint after := by
  refine .admit freshThree (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ .zero ⟨_,checkStatement,.inl rfl⟩ ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,bodyConversion⟩

theorem newNames : NewNames [.family block] (.point eqPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (3,.str .anonymous "eqK") := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [(0,ConLeche.eqName),(1,.str ConLeche.eqName "refl"),(2,.str ConLeche.eqName "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

theorem reaches : Admits [.point eqPoint,.family block] after :=
  .point ReservedEquality.reaches newNames eqStep.dispatch

/-! Reduction by K in the context after the theorem. -/

def row : RecursorRows.Row :=
  ⟨2,1,0,0,[.zero,one],[one],[prop,point,motive,proof],[point],[],proof,proof,[prop,point],[],rhs,rhsInst⟩

theorem afterCtor : after.1.constType 1 1 constructorType 0 := .inl typedCtor
theorem afterFormer : after.1.constType 0 1 formerType 0 := .inl typedFormer

theorem fire : Core.Red after.1 after.2 body (Expr.app (.app (.app (.app rhsInst prop) point) motive) proof) := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota_k _ _ row
    (ty := statement) (family := statement) (c := 0) (is := [point])
  · exact ⟨rfl,rfl,spine 2 [.zero,one] [prop,point,motive,proof,point,proof],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact spine 1 [one] [prop,point]
  · exact .inr ⟨member,.head _,rfl,rfl,rfl⟩
  · rfl
  · exact inferProof afterCtor
  · exact .inl rfl
  · exact fun h => (h rfl).elim
  · rfl
  · exact .inr ⟨member,.head _,constructor,rfl,rfl,rfl⟩
  · exact spine 0 [one] [prop,point,point]
  · rfl
  · rfl
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,constructor,rfl,rfl,rfl,rfl,rfl⟩,substRhs,rfl⟩
  · refine ⟨0,.inr ⟨member,.head _,constructor,.head _,rfl,rfl,rfl⟩,recursorType,
      .app (.app (.bvar 3) (.bvar 1)) (.bvar 0),.inl typedRec,?_,
      prop,inferStatement afterFormer,.zero,.inl rfl,rfl⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem reduceBody : Core.Red after.1 after.2 body proof :=
  baseFull (.red_trans _ _ _ fire (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)

theorem witness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point eqPoint,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      Core.Red Γ.1 Γ.2 body proof :=
  ⟨after,⟨_,reaches⟩,_,rfl,by decide,reduceBody⟩

end VLean.TermAdmission.EqualityElimination
