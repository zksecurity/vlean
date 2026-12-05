import Proof.TermAdmission.AccLargeEliminationBlock
import Spec.TermAdmission.Semantics

/-! A definition after the accessibility family whose declared type is a
recursor call into `Sort 1`. The major is `intro Z field` with the recursive
field `fun j p => p (Acc j)`. The equation fires and the minor discards its
induction hypothesis, so the declared type reduces to `Prop`, which the
value `(P : Prop) → P` inhabits. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.AccLarge
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck bind bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open CoreSoundness.IotaWitness (spine)
open PeanoLE (P constAt sortChecked fvarChecked)

local macro "accLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_lam <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

def one : Level := .succ .zero
def two : Level := .succ one
def fieldE : Expr := .lam N (.lam falseP (.app (.bvar 0) (accAt (.bvar 1))))
def motiveE : Expr := .lam N (.lam (accAt (.bvar 0)) (.sort one))
def hypE : Expr := .pi N (.pi falseP (.sort one))
def minorE : Expr := .lam N (.lam fieldType (.lam hypE P))
def majorE : Expr := apps C [Z,fieldE]
def computed : Expr := apps (.const 6 [two]) [motiveE,minorE,Z,majorE]
def point : Point := ⟨7,.str .anonymous "accLarge",0,computed,.definition falseP⟩

abbrev afterPoint := publishPoint after point

theorem afterN : after.1.constType 0 0 (.sort L) 0 := .inl PeanoLE.beforeN
theorem afterZ : after.1.constType 1 0 N 0 := .inl PeanoLE.beforeZ
theorem afterF : after.1.constType 4 0 formerType 0 := storedF (roles := roles) (.head _)
theorem afterC : after.1.constType 5 0 ctorType 0 := storedC (roles := roles) (.tail _ (.head _))
theorem afterRec : after.1.constType 6 1 recType 0 := storedRec (roles := roles) (.tail _ (.tail _ (.head _)))

section Typing
variable {G : Context}

theorem lamCheck {A b s bodyType : Expr} {u : Level}
    (dom : Core.Check G.1 G.2 A s) (ds : s = .sort u ∨ Core.Red G.1 G.2 s (.sort u))
    (body : Core.Check G.1 G.2 (plug [.fvar (Expr.lam A b).fvb A] 0 b) bodyType)
    (agree : Example.agrees (Expr.lam A b).fvb A bodyType)
    (bound : b.lbr ≤ 1) (fresh : (bind (Expr.lam A b).fvb 0 bodyType).fvb ≤ (Expr.lam A b).fvb)
    (cl : closedPair (.lam A b) (.pi A (bind (Expr.lam A b).fvb 0 bodyType))) :
    Core.Check G.1 G.2 (.lam A b) (.pi A (bind (Expr.lam A b).fvb 0 bodyType)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ u (Nat.le_refl _) (plugCorrect _ rfl _ _ bound) dom ds body
    (bindCorrect _ _ _ _ agree) fresh cl)

theorem checkZAt (hZ : G.1.constType 1 0 N 0) : Core.Check G.1 G.2 Z N := constAt hZ rfl rfl rfl

theorem checkFieldAt (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) : Core.Check G.1 G.2 fieldE fieldType := by
  have app : Core.Check G.1 G.2 (.app (.fvar 1 falseP) (accAt (.fvar 0 N))) (accAt (.fvar 0 N)) :=
    appCheck (Γ := G) (B := .bvar 0) (fvarChecked 1 falseP rfl) (accChecked hF (fvarChecked 0 N rfl) rfl)
      rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (G := G) (b := .app (.bvar 0) (accAt (.fvar 0 N))) (u := .zero) falseChecked (.inl rfl) app
    (by simp [Example.agrees,Example.bind,Expr.fvb,accAt,F,falseP,P,N,Core.Families.Example.Natural.N]) (by decide) (by decide) ⟨rfl,rfl⟩
  exact lamCheck (G := G) (b := .lam falseP (.app (.bvar 0) (accAt (.bvar 1)))) (u := L) (constAt hN rfl rfl rfl) (.inl rfl) inner
    (by simp [Example.agrees,Example.bind,Expr.fvb,accAt,F,N,falseP,P,Core.Families.Example.Natural.N]) (by decide) (by decide) ⟨rfl,rfl⟩

theorem checkMotiveAt (hN : G.1.constType 0 0 (.sort L) 0) (hF : G.1.constType 4 0 formerType 0) :
    Core.Check G.1 G.2 motiveE (motTypeAt two) := by
  have inner := lamCheck (G := G) (b := .sort one) (u := .zero) (accChecked hF (fvarChecked 0 N rfl) rfl) (.inl rfl)
    (sortChecked one) (by simp [Example.agrees]) (by decide) (by decide) ⟨rfl,rfl⟩
  exact lamCheck (G := G) (b := .lam (accAt (.bvar 0)) (.sort one)) (u := L) (constAt hN rfl rfl rfl) (.inl rfl) inner
    (by simp [Example.agrees,Example.bind,Expr.fvb,accAt,F,N,Core.Families.Example.Natural.N]) (by decide) (by decide) ⟨rfl,rfl⟩

end Typing

theorem checkHyp : Core.Check after.1 after.2 hypE (.sort two) :=
  piCheck (Γ := after) (A := N) (B := .pi falseP (.sort one)) (constAt afterN rfl rfl rfl)
    (piCheck (Γ := after) (A := falseP) (B := .sort one) falseChecked (sortChecked one) (.limax_zero_l _) rfl)
    (.limax_pos _ _ _ rfl (.lmax_explicit _ _ 1 2
      (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))
      (.loffset_succ _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))))) rfl

def minorInferred : Expr := .pi N (.pi fieldType (.pi hypE (.sort one)))

theorem checkMinor : Core.Check after.1 after.2 minorE minorInferred := by
  have c3 := lamCheck (G := after) (b := P) (u := two) checkHyp (.inl rfl) (sortChecked .zero)
    (by simp [Example.agrees]) (by decide) (by decide) ⟨rfl,rfl⟩
  have c2 := lamCheck (G := after) (b := .lam hypE P) (u := .zero) (fieldChecked afterN afterF) (.inl rfl) c3
    (by simp [Example.agrees,Example.bind,Expr.fvb,hypE,falseP,P,N,Core.Families.Example.Natural.N])
    (by decide) (by decide) ⟨rfl,rfl⟩
  exact lamCheck (G := after) (b := .lam fieldType (.lam hypE P)) (u := L) (constAt afterN rfl rfl rfl) (.inl rfl) c2
    (by simp [Example.agrees,Example.bind,Expr.fvb,hypE,falseP,fieldType,accAt,F,P,N,Core.Families.Example.Natural.N])
    (by decide) (by decide) ⟨rfl,rfl⟩

theorem shapeSort (l : Level) : Shape after.1 (.sort l) :=
  .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial

theorem toMotive {x y : Expr} (red : Core.Red after.1 after.2 (.app (.app motiveE x) y) (.sort one))
    (cl : (Expr.app (.app motiveE x) y).lbr = 0) :
    Core.DefEq after.1 after.2 (.sort one) (.app (.app motiveE x) y) true := by
  have forward : Core.DefEq after.1 after.2 (.app (.app motiveE x) y) (.sort one) true :=
    baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeSort one) ⟨cl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,cl,.inr rfl⟩)

def hypExpected : Expr :=
  .pi N (.pi falseP (.app (.app motiveE (.bvar 1)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))
def minorExpected : Expr :=
  .pi N (.pi fieldType (.pi hypExpected (.app (.app motiveE (.bvar 2)) (apps C [.bvar 2,.bvar 1]))))

theorem minorConversion : Core.DefEq after.1 after.2 minorInferred minorExpected true := by
  let i := Expr.fvar 0 N
  let f := Expr.fvar 1 fieldType
  let j := Expr.fvar 2 N
  let p := Expr.fvar 3 falseP
  have hypInner : Core.DefEq after.1 after.2 (.pi falseP (.sort one))
      (.pi falseP (.app (.app motiveE j) (.app (.app f j) (.bvar 0)))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 3 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => toMotive (y := .app (.app f j) p) (Recursive.betaChainRow (k := 1) rfl rfl) rfl) ⟨rfl,rfl,.inr rfl⟩)
  have hyp : Core.DefEq after.1 after.2 hypE
      (.pi N (.pi falseP (.app (.app motiveE (.bvar 1)) (.app (.app f (.bvar 1)) (.bvar 0))))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => hypInner) ⟨rfl,rfl,.inr rfl⟩)
  have third : Core.DefEq after.1 after.2 (.pi hypE (.sort one))
      (.pi (.pi N (.pi falseP (.app (.app motiveE (.bvar 1)) (.app (.app f (.bvar 1)) (.bvar 0)))))
        (.app (.app motiveE i) (apps C [i,f]))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun _ => hyp) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toMotive (Recursive.betaChainRow (k := 1) rfl rfl) rfl) ⟨rfl,rfl,.inr rfl⟩)
  have second : Core.DefEq after.1 after.2 (.pi fieldType (.pi hypE (.sort one)))
      (.pi fieldType (.pi hypExpected (.app (.app motiveE i) (apps C [i,.bvar 1])))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => third) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => second) ⟨rfl,rfl,.inr rfl⟩)

theorem checkRec : Core.Check after.1 after.2 (.const 6 [two]) (recTypeAt two) :=
  baseFull (.check_const 6 1 0 _ _ _ rfl afterRec (by accLevels) ⟨rfl,rfl⟩)

theorem checkMajor : Core.Check after.1 after.2 majorE (accAt Z) := by
  have f := appCheck (Γ := after) (B := .pi fieldType (accAt (.bvar 1))) (constAt afterC rfl rfl rfl)
    (checkZAt afterZ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := after) (B := accAt Z) f (checkFieldAt afterN afterF) rfl (by decide) ⟨rfl,rfl⟩

theorem checkComputed : Core.Check after.1 after.2 computed (.app (.app motiveE Z) majorE) := by
  have f1 := appCheck (Γ := after) checkRec (checkMotiveAt afterN afterF) rfl (by decide) ⟨rfl,rfl⟩
  have f2 := baseFull (.check_app _ _ _ _ _ _ _ f1 (.inl rfl) checkMinor (fun _ => minorConversion)
    (plugCorrect _ rfl _ 0 (by decide)) ⟨rfl,rfl⟩)
  have f3 := appCheck (Γ := after) f2 (checkZAt afterZ) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := after) f3 checkMajor rfl (by decide) ⟨rfl,rfl⟩

theorem typeSort : HasSort after computed one :=
  ⟨_,checkComputed,.inr (Recursive.betaChainRow (k := 1) rfl rfl)⟩

/-! The constructor equation fires on `intro Z field`. Four beta steps enter
the branch and three enter the minor, which returns `Prop`. -/

def row : RecursorRows.Row :=
  ⟨6,5,0,0,[two],[],[motiveE,minorE],[Z],[],majorE,majorE,[],[Z,fieldE],rhs,rhsAt two⟩

local macro "accIota" : tactic => `(tactic| (
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨rfl,rfl,spine 6 [two] [motiveE,minorE,Z,majorE],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => absurd h (by decide)
  · exact spine 5 [] [Z,fieldE]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,ctor,rfl,rfl,rfl,rfl,rfl⟩,by accLevels,rfl⟩
  · right
    refine ⟨4,0,0,recType,.app (.app (.bvar 3) (.bvar 1)) (.bvar 0),recTypeAt two,accAt Z,
      .app (.app motiveE Z) (.bvar 0),ctorType,ctorType,accAt Z,[],[],[Z],[],[Z],F,
      .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,
      ?_,?_,by accLevels,?_,spine 4 [] [Z],rfl,.inl rfl,.nil,?_,.linst_skip _ _ rfl rfl,?_,
      fun _ => ⟨spine 4 [] [Z],rfl,.cons (fun h => (h rfl).elim) .nil⟩⟩
    · first | exact afterRec | exact .inl afterRec
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · repeat' first | exact .nil _ | refine .step _ _ _ _ _ _ trivial (plugCorrect _ rfl _ 0 (by decide)) ?_
    · first | exact afterC | exact .inl afterC
    · refine .step _ _ _ _ _ _ ⟨N,?_,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      · first | exact checkZAt afterZ | exact checkZAt (.inl afterZ)
      refine .step _ _ _ _ _ _ ⟨fieldType,?_,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      · first | exact checkFieldAt afterN afterF | exact checkFieldAt (.inl afterN) (.inl afterF)
      exact .nil _
  · exact ⟨rfl,rfl⟩))

theorem fireAfter : Core.Red after.1 after.2 computed (apps (rhsAt two) [motiveE,minorE,Z,fieldE]) := by
  accIota

theorem reduceAfter : Core.Red after.1 after.2 computed P :=
  baseFull (.red_trans _ _ _ fireAfter (Recursive.betaChainRow (k := 6) rfl rfl) ⟨rfl,rfl⟩)

theorem bodyConversion : Converts after P computed := by
  have back : Core.DefEq after.1 after.2 computed P false :=
    baseFull (.defeq_red _ _ _ false false false reduceAfter (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeSort .zero) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_symm _ _ false false back ⟨rfl,rfl,.inl rfl⟩))

/-! Admission of the definition. -/

theorem freshSeven : Fresh after 7 := by
  rintro n t q ((old | ⟨e,he,eq,_,_⟩) | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq
  · rw [entries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> cases eq

theorem pointStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical [.family block,.family UserRecursive.block]) p = true)
    after point afterPoint := by
  refine .admit freshSeven (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one typeSort ?_ ?_
  · intro v hv
    obtain rfl := Option.some.inj hv
    exact ⟨⟨rfl,rfl,by decide⟩,_,falseChecked,bodyConversion⟩
  · intro v bad; cases bad

theorem pointNames : NewNames [.family block,.family UserRecursive.block] (.point point) := by
  intro c hc prev hp old ho
  obtain rfl : c = (point.index,point.name) := List.mem_singleton.mp hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · change old ∈ [_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  · change old ∈ [_,_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesPoint : Admits [.point point,.family block,.family UserRecursive.block] afterPoint :=
  .point reaches pointNames pointStep

theorem fireAfterPoint :
    Core.Red afterPoint.1 afterPoint.2 computed (apps (rhsAt two) [motiveE,minorE,Z,fieldE]) := by
  accIota

theorem reduceAfterPoint : Core.Red afterPoint.1 afterPoint.2 computed P :=
  baseFull (.red_trans _ _ _ fireAfterPoint (Recursive.betaChainRow (k := 6) rfl rfl) ⟨rfl,rfl⟩)

theorem covered : ∀ d ∈ [Declaration.point point,.family block,.family UserRecursive.block], Covered d := by
  intro d hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inl unprotected
  · exact .inl UserRecursive.unprotected

end VLean.TermAdmission.AccLarge

namespace VLean.TermAdmission.AccLargeElimination
open Core Core.Admission CoreSoundness

/-- A single-constructor recursive Prop family can eliminate into Type.
The recursive field points to an earlier-accessibility proof for each
possible predecessor. The chosen relation is constantly false. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let falseProp : Expr := .pi prop (.bvar 0)
    let acc (i : Expr) := Expr.app (.const 4 []) i
    let fieldType : Expr := .pi N (.pi falseProp (acc (.bvar 1)))
    let field : Expr := .lam N (.lam falseProp (.app (.bvar 0) (acc (.bvar 1))))
    let motive : Expr := .lam N (.lam (acc (.bvar 0)) (.sort one))
    let minor : Expr := .lam N (.lam fieldType (.lam (.pi N (.pi falseProp (.sort one))) prop))
    let major : Expr := Families.apps (.const 5 []) [Z,field]
    let computed : Expr := Families.apps (.const 6 [.succ one]) [motive,minor,Z,major]
    let declaration : Point := ⟨7,.str .anonymous "accLarge",0,computed,.definition falseProp⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block)
      (pm m : Families.Member) (zero succ ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort one ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ m.numIndices = 1 ∧ ctor.numFields = 2 ∧
      m.former.index = 4 ∧ ctor.index = 5 ∧ m.recursor.index = 6 ∧
      m.former.type = .pi N prop ∧ ctor.type = .pi N (.pi fieldType (acc (.bvar 1))) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed prop :=
  ⟨AccLarge.afterPoint,⟨_,AccLarge.reachesPoint⟩,UserRecursive.block,AccLarge.block,UserRecursive.member,
    AccLarge.member,Families.Example.Natural.zeroCtorAt UserRecursive.root,
    Families.Example.Natural.succCtorAt UserRecursive.root,AccLarge.ctor,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    AccLarge.covered,trivial,AccLarge.reduceAfterPoint⟩

end VLean.TermAdmission.AccLargeElimination
