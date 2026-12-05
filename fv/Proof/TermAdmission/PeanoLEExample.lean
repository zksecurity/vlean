import Proof.TermAdmission.PeanoLEBlock
import Spec.TermAdmission.Semantics

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.PeanoLE
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plugCorrect appCheck appInfer piCheck)
open Core.Families.Example.Natural (N Z S L)
open CoreSoundness.IotaWitness (spine)

/-! The theorem `leRefl` eliminates `step Z Z (refl Z)` with the
induction hypothesis as step minor. -/

def reflZ := Expr.app RF Z
def stepZZ := apps ST [Z,Z,reflZ]
def leZZ := leAt Z Z
def Mo := Expr.lam N (.lam (leAt Z (.bvar 0)) leZZ)
def stepMinor := Expr.lam N (.lam (leAt Z (.bvar 0)) (.lam leZZ (.bvar 0)))
def args := [Z,Mo,reflZ,stepMinor,Expr.app S Z,stepZZ]
def body := apps R args
def point : Point := ⟨8,.str .anonymous "leRefl",0,leZZ,.theoremDecl body⟩

theorem afterN : after.1.constType 0 0 (.sort L) 0 := .inl beforeN
theorem afterZ : after.1.constType 1 0 N 0 := .inl beforeZ
theorem afterS : after.1.constType 2 0 (.pi N N) 0 := .inl beforeS
theorem afterF : after.1.constType 4 0 formerType 0 := storedF (roles := roles) (.head _)
theorem afterRefl : after.1.constType 5 0 reflType 0 := storedRefl (roles := roles) (.tail _ (.head _))
theorem afterStep : after.1.constType 6 0 stepType 0 := storedStep (roles := roles) (.tail _ (.tail _ (.head _)))
theorem afterRec : after.1.constType 7 0 recType 0 := storedRec (roles := roles) (.tail _ (.tail _ (.tail _ (.head _))))

section Typing
variable {G : Context}

theorem shapeLe {u v : Expr} (elim : G.1.eliminator 4 = false) (op : G.1.natOpClass 4 = 0) :
    Shape G.1 (leAt u v) :=
  .shape_const _ 4 [] [u,v] (spine 4 [] [u,v]) elim (fun h => (h op).elim) (fun h => by rw [op] at h; cases h)

end Typing

theorem checkZ : Core.Check after.1 after.2 Z N := constAt afterZ rfl rfl rfl
theorem checkReflZ : Core.Check after.1 after.2 reflZ leZZ :=
  appCheck (Γ := after) (B := leAt (.bvar 0) (.bvar 0)) (constAt afterRefl rfl rfl rfl) checkZ rfl (by decide) ⟨rfl,rfl⟩

theorem checkStepZZ : Core.Check after.1 after.2 stepZZ (leAt Z (.app S Z)) := by
  have f := appCheck (Γ := after) (B := .pi N (.pi (leAt (.bvar 1) (.bvar 0)) (leAt (.bvar 2) (.app S (.bvar 1)))))
    (constAt afterStep rfl rfl rfl) checkZ rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := after) (B := .pi (leAt Z (.bvar 0)) (leAt Z (.app S (.bvar 1)))) f checkZ rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := after) (B := leAt Z (.app S Z)) g checkReflZ rfl (by decide) ⟨rfl,rfl⟩

theorem checkLeZZ : Core.Check after.1 after.2 leZZ P := leChecked afterF checkZ checkZ rfl rfl


theorem checkN : Core.Check after.1 after.2 N (.sort L) := constAt afterN rfl rfl rfl

theorem checkMo : Core.Check after.1 after.2 Mo (.pi N (.pi (leAt Z (.bvar 0)) P)) := by
  let y := Expr.fvar 0 N
  have inner : Core.Check after.1 after.2 (.lam (leAt Z y) leZZ) (.pi (leAt Z y) P) :=
    baseFull (.check_lam _ _ _ _ _ _ 1 .zero (by decide) (.inst_skip _ _ _ rfl (by decide))
      (leChecked afterF checkZ (fvarChecked 0 N rfl) rfl rfl) (.inl rfl) checkLeZZ
      (.abs_skip _ _ _ _ (.snoc [] 1 _ (.nil 2)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  exact baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (plugCorrect _ rfl _ 0 (by decide))
    checkN (.inl rfl) inner (Example.bindCorrect _ 0 0 N (by simp [Example.agrees,y,leAt,leZZ,F,P,Z,N,Core.Families.Example.Natural.Z,Core.Families.Example.Natural.N])) (by decide) ⟨rfl,rfl⟩)

def stepMinorInferred := Expr.pi N (.pi (leAt Z (.bvar 0)) (.pi leZZ leZZ))

theorem checkStepMinor : Core.Check after.1 after.2 stepMinor stepMinorInferred := by
  let y := Expr.fvar 0 N
  have innermost : Core.Check after.1 after.2 (.lam leZZ (.bvar 0)) (.pi leZZ leZZ) :=
    baseFull (.check_lam _ _ _ _ _ _ 2 .zero (by decide) (plugCorrect _ rfl _ 0 (by decide))
      checkLeZZ (.inl rfl) (fvarChecked 2 leZZ rfl)
      (.abs_skip _ _ _ _ (.snoc [] 2 _ (.nil 3)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  have inner : Core.Check after.1 after.2 (.lam (leAt Z y) (.lam leZZ (.bvar 0))) (.pi (leAt Z y) (.pi leZZ leZZ)) :=
    baseFull (.check_lam _ _ _ _ _ _ 1 .zero (by decide) (.inst_skip _ _ _ rfl (by decide))
      (leChecked afterF checkZ (fvarChecked 0 N rfl) rfl rfl) (.inl rfl) innermost
      (.abs_skip _ _ _ _ (.snoc [] 1 _ (.nil 2)) (by decide)) (by decide) ⟨rfl,rfl⟩)
  exact baseFull (.check_lam _ _ _ _ _ _ 0 L (by decide) (plugCorrect _ rfl _ 0 (by decide))
    checkN (.inl rfl) inner (Example.bindCorrect _ 0 0 N (by simp [Example.agrees,y,leAt,leZZ,F,P,Z,N,Core.Families.Example.Natural.Z,Core.Families.Example.Natural.N])) (by decide) ⟨rfl,rfl⟩)

theorem shapeAfter (u v : Expr) : Shape after.1 (leAt u v) := shapeLe rfl rfl

theorem fromMo {u v : Expr} (red : Core.Red after.1 after.2 (.app (.app Mo u) v) leZZ)
    (lu : u.lbr = 0) (lv : v.lbr = 0) (strict : Bool) :
    Core.DefEq after.1 after.2 (.app (.app Mo u) v) leZZ strict :=
  baseFull (.defeq_red _ _ _ strict strict false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeAfter _ _) ⟨by simp [Expr.lbr,Mo,lu,lv,leZZ,leAt,F,Z,Core.Families.Example.Natural.Z,
      Core.Families.Example.Natural.N,N],rfl,by cases strict <;> simp⟩)

theorem toMo {u v : Expr} (red : Core.Red after.1 after.2 (.app (.app Mo u) v) leZZ)
    (lu : u.lbr = 0) (lv : v.lbr = 0) :
    Core.DefEq after.1 after.2 leZZ (.app (.app Mo u) v) true :=
  baseFull (.defeq_symm _ _ true true (fromMo red lu lv true)
    ⟨rfl,by simp [Expr.lbr,Mo,lu,lv,leZZ,leAt,F,Z,Core.Families.Example.Natural.Z,
      Core.Families.Example.Natural.N,N],.inr rfl⟩)

def stepMinorExpected := Expr.pi N (.pi (leAt Z (.bvar 0)) (.pi (.app (.app Mo (.bvar 1)) (.bvar 0))
  (.app (.app Mo (.app S (.bvar 2))) (apps ST [Z,.bvar 2,.bvar 1]))))

theorem stepMinorConversion :
    Core.DefEq after.1 after.2 stepMinorInferred stepMinorExpected true := by
  let y := Expr.fvar 0 N
  let w := Expr.fvar 1 (leAt Z y)
  have third : Core.DefEq after.1 after.2 (.pi leZZ leZZ)
      (.pi (.app (.app Mo y) w) (.app (.app Mo (.app S y)) (apps ST [Z,y,w]))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun _ => toMo (Recursive.betaChainRow (k := 1) rfl rfl) rfl rfl)
      (by decide) (by decide) (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toMo (Recursive.betaChainRow (k := 1) rfl rfl) rfl rfl) ⟨rfl,rfl,.inr rfl⟩)
  have second : Core.DefEq after.1 after.2 (.pi (leAt Z y) (.pi leZZ leZZ))
      (.pi (leAt Z y) (.pi (.app (.app Mo y) (.bvar 0)) (.app (.app Mo (.app S y)) (apps ST [Z,y,.bvar 1])))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide)) (fun _ => third) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide)) (fun _ => second) ⟨rfl,rfl,.inr rfl⟩)

theorem applyConv {f u A A' B : Expr} (fn : Core.Check after.1 after.2 f (.pi A B))
    (typed : Core.Check after.1 after.2 u A') (conv : Core.DefEq after.1 after.2 A' A true)
    (inst : Inst B [u] 0 B) (cl : closedPair (.app f u) B) :
    Core.Check after.1 after.2 (.app f u) B :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) typed (fun _ => conv) inst cl)

theorem checkBody : Core.Check after.1 after.2 body (.app (.app Mo (.app S Z)) stepZZ) := by
  have start := constAt afterRec rfl rfl rfl
  have f1 := appCheck (Γ := after) start checkZ rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := after) f1 checkMo rfl (by decide) ⟨rfl,rfl⟩
  have f3 := applyConv f2 checkReflZ (toMo (Recursive.betaChainRow (k := 1) rfl rfl) rfl rfl)
    (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have f4 := applyConv f3 checkStepMinor stepMinorConversion (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  have f5 := appCheck (Γ := after) f4 (succChecked afterS checkZ rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := after) f5 checkStepZZ rfl (by decide) ⟨rfl,rfl⟩

/-! Admission of the theorem. -/

theorem bodyConversion : Converts after (.app (.app Mo (.app S Z)) stepZZ) leZZ :=
  .inr (fromMo (Recursive.betaChainRow (k := 1) rfl rfl) rfl rfl false)

abbrev afterPoint := publishPoint after point

theorem freshEight : Fresh after 8 := by
  rintro n t q ((old | ⟨e,he,eq,_,_⟩) | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq
  · rw [entries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem pointStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical [.family block,.family UserRecursive.block]) p = true)
    after point afterPoint := by
  refine .admit freshEight (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ .zero ⟨_,checkLeZZ,.inl rfl⟩ ?_ (fun _ _ => rfl)
  intro v hv
  obtain rfl := Option.some.inj hv
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,bodyConversion⟩

theorem pointNames : NewNames [.family block,.family UserRecursive.block] (.point point) := by
  intro c hc prev hp old ho
  obtain rfl : c = (point.index,point.name) := List.mem_singleton.mp hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · change old ∈ [_,_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  · change old ∈ [_,_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reachesPoint : Admits [.point point,.family block,.family UserRecursive.block] afterPoint :=
  .point reaches pointNames pointStep

/-! The step equation fires at the root, then the refl equation. -/

theorem pZ : Core.Check afterPoint.1 afterPoint.2 Z N := constAt (.inl afterZ) rfl rfl rfl
theorem pReflZ : Core.Check afterPoint.1 afterPoint.2 reflZ leZZ :=
  appCheck (Γ := afterPoint) (B := leAt (.bvar 0) (.bvar 0)) (constAt (.inl afterRefl) rfl rfl rfl) pZ
    rfl (by decide) ⟨rfl,rfl⟩

def stepRow : RecursorRows.Row :=
  ⟨7,6,0,1,[],[],[Z,Mo,reflZ,stepMinor],[.app S Z],[],stepZZ,stepZZ,[Z],[Z,reflZ],stepBody,stepBody⟩
def reflRow : RecursorRows.Row :=
  ⟨7,5,0,0,[],[],[Z,Mo,reflZ,stepMinor],[Z],[],reflZ,reflZ,[Z],[],reflBody,reflBody⟩

def reduct := apps stepBody [Z,Mo,reflZ,stepMinor,Z,reflZ]
def innerCall := apps R [Z,Mo,reflZ,stepMinor,Z,reflZ]
def reflReduct := apps reflBody [Z,Mo,reflZ,stepMinor]

local macro "peelRecursor" : tactic => `(tactic|
  repeat' first
  | exact .nil _
  | refine .step _ _ _ _ _ _ trivial (plugCorrect _ rfl _ 0 (by decide)) ?_)

theorem stepRoot : Recursive.IotaStep afterPoint.1 afterPoint.2 (Recursive.Full afterPoint.1 afterPoint.2)
    .ordinary body reduct := by
  apply Recursive.IotaStep.red_iota _ _ stepRow
  · exact ⟨rfl,rfl,spine 7 [] args,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => absurd h (by decide)
  · exact spine 6 [] [Z,Z,reflZ]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,stepCtor,rfl,rfl,rfl,rfl,rfl⟩,.linsts_skip _ _ rfl rfl,rfl⟩
  · right
    refine ⟨4,1,0,recType,.app (.app (.bvar 4) (.bvar 1)) (.bvar 0),recType,leAt Z (.app S Z),
      .app (.app Mo (.app S Z)) (.bvar 0),stepType,stepType,leAt Z (.app S Z),[],[Z],[.app S Z],[Z],[.app S Z],F,
      .inr ⟨member,.head _,stepCtor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,stepCtor,.tail _ (.head _),rfl,rfl,rfl⟩,
      .inl afterRec,?_,.linst_skip _ _ rfl rfl,?_,spine 4 [] [Z,.app S Z],rfl,.inl rfl,
      .cons (fun h => (h rfl).elim) .nil,.inl afterStep,.linst_skip _ _ rfl rfl,?_,
      fun _ => ⟨spine 4 [] [Z,.app S Z],rfl,.cons (fun h => (h rfl).elim) .nil⟩⟩
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · peelRecursor
    · refine .step _ _ _ _ _ _ ⟨N,pZ,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      refine .step _ _ _ _ _ _ ⟨N,pZ,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      refine .step _ _ _ _ _ _ ⟨leZZ,pReflZ,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      exact .nil _
  · exact ⟨rfl,rfl⟩

theorem reflRoot : Recursive.IotaStep afterPoint.1 afterPoint.2 (Recursive.Full afterPoint.1 afterPoint.2)
    .ordinary innerCall reflReduct := by
  apply Recursive.IotaStep.red_iota _ _ reflRow
  · exact ⟨rfl,rfl,spine 7 [] [Z,Mo,reflZ,stepMinor,Z,reflZ],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => absurd h (by decide)
  · exact spine 5 [] [Z]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,reflCtor,rfl,rfl,rfl,rfl,rfl⟩,.linsts_skip _ _ rfl rfl,rfl⟩
  · right
    refine ⟨4,0,0,recType,.app (.app (.bvar 4) (.bvar 1)) (.bvar 0),recType,leZZ,
      .app (.app Mo Z) (.bvar 0),reflType,reflType,leZZ,[],[Z],[Z],[Z],[Z],F,
      .inr ⟨member,.head _,reflCtor,rfl,rfl,rfl⟩,.inr ⟨member,.head _,reflCtor,.head _,rfl,rfl,rfl⟩,
      .inl afterRec,?_,.linst_skip _ _ rfl rfl,?_,spine 4 [] [Z,Z],rfl,.inl rfl,
      .cons (fun h => (h rfl).elim) .nil,.inl afterRefl,.linst_skip _ _ rfl rfl,?_,
      fun _ => ⟨spine 4 [] [Z,Z],rfl,.cons (fun h => (h rfl).elim) .nil⟩⟩
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · peelRecursor
    · refine .step _ _ _ _ _ _ ⟨N,pZ,fun h => (h rfl).elim⟩ (plugCorrect _ rfl _ 0 (by decide)) ?_
      exact .nil _
  · exact ⟨rfl,rfl⟩

theorem usesStep : Recursive.UsesIota afterPoint.1 afterPoint.2 .ordinary body reduct :=
  ⟨_,stepRoot,fun _ h => h⟩

theorem reduceReduct : Core.Red afterPoint.1 afterPoint.2 reduct reflZ := by
  have r1 : Core.Red afterPoint.1 afterPoint.2 reduct innerCall := Recursive.betaChainRow (k := 8) rfl rfl
  have r2 : Core.Red afterPoint.1 afterPoint.2 innerCall reflReduct :=
    Recursive.deriveFull (.iota reflRoot)
  have r3 : Core.Red afterPoint.1 afterPoint.2 reflReduct reflZ := Recursive.betaChainRow (k := 3) rfl rfl
  exact baseFull (.red_trans _ _ _ r1 (baseFull (.red_trans _ _ _ r2 r3 ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩)

end VLean.TermAdmission.PeanoLE

namespace VLean.TermAdmission.PeanoLEExample
open Core Core.Admission CoreSoundness

/-- An indexed recursive proposition over a user-defined Peano type passes
admission. The step minor returns the induction hypothesis, so the step
equation's recursive call reduces in turn by the refl equation. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let le (a b : Expr) : Expr := .app (.app (.const 4 []) a) b
    let reflZ : Expr := .app (.const 5 []) Z
    let stepZZ : Expr := .app (.app (.app (.const 6 []) Z) Z) reflZ
    let motive : Expr := .lam N (.lam (le Z (.bvar 0)) (le Z Z))
    let stepMinor : Expr := .lam N (.lam (le Z (.bvar 0)) (.lam (le Z Z) (.bvar 0)))
    let body : Expr := Families.apps (.const 7 []) [Z,motive,reflZ,stepMinor,.app S Z,stepZZ]
    let d : Point := ⟨8,.str .anonymous "leRefl",0,le Z Z,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block) (pm m : Families.Member)
      (zero succ refl step : Families.Constructor),
      h.declarations = [.point d,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort (.succ .zero) ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      canonical h.declarations 0 = none ∧
      b.recursive = true ∧ b.numUniverses = 0 ∧ b.numParams = 1 ∧ b.large = false ∧
      b.members = [m] ∧ m.numIndices = 1 ∧ m.ctors = [refl,step] ∧
      m.former.index = 4 ∧ refl.index = 5 ∧ step.index = 6 ∧ m.recursor.index = 7 ∧
      refl.numFields = 0 ∧ step.numFields = 2 ∧
      m.former.type = .pi N (.pi N (.sort .zero)) ∧
      refl.type = .pi N (le (.bvar 0) (.bvar 0)) ∧
      step.type = .pi N (.pi N (.pi (le (.bvar 1) (.bvar 0)) (le (.bvar 2) (.app S (.bvar 1))))) ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .ordinary body reduct ∧
        Core.Red Γ.1 Γ.2 reduct reflZ) := by
  intro N Z S le reflZ stepZZ motive stepMinor body d
  refine ⟨PeanoLE.afterPoint,⟨_,PeanoLE.reachesPoint⟩,UserRecursive.block,PeanoLE.block,UserRecursive.member,
    PeanoLE.member,Families.Example.Natural.zeroCtorAt UserRecursive.root,
    Families.Example.Natural.succCtorAt UserRecursive.root,PeanoLE.reflCtor,PeanoLE.stepCtor,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,?_,trivial,PeanoLE.reduct,PeanoLE.usesStep,PeanoLE.reduceReduct⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · intro pin
    exact absurd pin (by decide)
  · exact .inl PeanoLE.unprotected
  · exact .inl UserRecursive.unprotected

end VLean.TermAdmission.PeanoLEExample
