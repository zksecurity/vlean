import Proof.Families.RecursiveTreeStepWitness
import Proof.TermAdmission.Enumeration
import Proof.CoreSoundness.RecursorConversion
import Spec.TermAdmission.Semantics

/-! A definition after the function-field tree `FunctionTreeAfter` whose type
compares two recursor calls. The first call eliminates `node f left`, and the
tree's equation reduces it to the recursive call `rec motive minor (f left)`
beneath the lambda of the recursive hypothesis. The identity function checks
against the type through that reduction. -/

set_option autoImplicit false
namespace VLean.TermAdmission.FunctionFieldElimination
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck bind bindCorrect)
open Core.Families.Example.FunctionTreeAfter
  (block member ctor priorContext priorAdmitted treeRoles recType rhs priorTag)
open CoreSoundness.IotaWitness (spine)

def one : Level := .succ .zero
def two : Level := .succ one
def tagE : Expr := .const 0 []
def leftE : Expr := .const 1 []
def treeE : Expr := .const 4 []
def nodeE : Expr := .const 5 []
def fieldTy : Expr := .pi tagE treeE
def hypTy : Expr := .pi tagE (.sort one)
def motiveE : Expr := .lam treeE (.sort one)
def minorE : Expr := .lam fieldTy (.lam tagE (.lam hypTy (.app (.bvar 0) (.bvar 1))))
def recE : Expr := .const 6 [two]
def compute (f : Expr) : Expr := apps recE [motiveE,minorE,apps nodeE [f,leftE]]
def recur (f : Expr) : Expr := apps recE [motiveE,minorE,.app f leftE]
def typeE : Expr := .pi fieldTy (.pi (compute (.bvar 0)) (recur (.bvar 1)))
def bodyE : Expr := .lam fieldTy (.lam (compute (.bvar 0)) (.bvar 0))
def point : Point := ⟨7,.str .anonymous "treeFieldId",0,typeE,.definition bodyE⟩

/-- The context after Choice and the tree. -/
abbrev before : Context := published treeRoles priorContext block
abbrev after : Context := publishPoint before point

def f0 : Expr := .fvar 0 fieldTy

/-! Typing in the context after the tree. -/

private theorem typedTag : before.1.constType 0 0 (.sort one) 0 := .inl priorTag
private theorem typedLeft : before.1.constType 1 0 tagE 0 := .inl (.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩)
private theorem typedTree : before.1.constType 4 0 (.sort one) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem typedNode : before.1.constType 5 0 (.pi fieldTy (.pi tagE treeE)) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem typedRec : before.1.constType 6 1 recType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

private theorem fixedConst {i : Nat} {t : Expr} (hit : before.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check before.1 before.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

private theorem checkTag : Core.Check before.1 before.2 tagE (.sort one) := fixedConst typedTag rfl rfl rfl
private theorem checkLeft : Core.Check before.1 before.2 leftE tagE := fixedConst typedLeft rfl rfl rfl
private theorem checkTree : Core.Check before.1 before.2 treeE (.sort one) := fixedConst typedTree rfl rfl rfl
private theorem checkNode : Core.Check before.1 before.2 nodeE (.pi fieldTy (.pi tagE treeE)) :=
  fixedConst typedNode rfl rfl rfl

private theorem checkField : Core.Check before.1 before.2 fieldTy (.sort one) :=
  piCheck (Γ := before) checkTag checkTree (.limax_same _) rfl

/-- A Pi whose domain and body reach their sorts by reduction. -/
private theorem piCheckRed {A B s t : Expr} {u v w : Level}
    (dom : Core.Check before.1 before.2 A s) (ds : s = .sort u ∨ Core.Red before.1 before.2 s (.sort u))
    (body : Core.Check before.1 before.2 (plug [.fvar (Expr.pi A B).fvb A] 0 B) t)
    (bs : t = .sort v ∨ Core.Red before.1 before.2 t (.sort v))
    (imax : LIMaxS u v w) (bound : B.lbr ≤ 1) (cl : (Expr.pi A B).lbr = 0) :
    Core.Check before.1 before.2 (.pi A B) (.sort w) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (plugCorrect _ rfl _ _ bound)
    dom ds body bs imax ⟨cl,rfl⟩)

/-- A lambda whose domain reaches its sort by reduction. -/
private theorem lamCheckRed {A b s bodyType : Expr} {u : Level}
    (dom : Core.Check before.1 before.2 A s) (ds : s = .sort u ∨ Core.Red before.1 before.2 s (.sort u))
    (body : Core.Check before.1 before.2 (plug [.fvar (Expr.lam A b).fvb A] 0 b) bodyType)
    (agree : Example.agrees (Expr.lam A b).fvb A bodyType)
    (bound : b.lbr ≤ 1) (fresh : (bind (Expr.lam A b).fvb 0 bodyType).fvb ≤ (Expr.lam A b).fvb)
    (cl : closedPair (.lam A b) (.pi A (bind (Expr.lam A b).fvb 0 bodyType))) :
    Core.Check before.1 before.2 (.lam A b) (.pi A (bind (Expr.lam A b).fvb 0 bodyType)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ u (Nat.le_refl _) (plugCorrect _ rfl _ _ bound) dom ds body
    (bindCorrect _ _ _ _ agree) fresh cl)

private theorem motiveRed {G : Context} {x : Expr} (lc : x.lbr = 0) :
    Core.Red G.1 G.2 (.app motiveE x) (.sort one) :=
  Recursive.beta lc (b := .sort one) (by decide) ⟨lc,rfl⟩

private theorem toMotive {G : Context} {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.sort one) (.app motiveE x) true := by
  have forward : Core.DefEq G.1 G.2 (.app motiveE x) (.sort one) true :=
    baseFull (.defeq_red _ _ _ true true false (motiveRed lc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨lc,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,lc,.inr rfl⟩)

private theorem checkMotive : Core.Check before.1 before.2 motiveE (.pi treeE (.sort two)) :=
  baseFull (.check_lam _ _ _ _ _ _ 0 one (by decide) (.inst_skip _ _ _ rfl (by decide))
    checkTree (.inl rfl) (baseFull (.check_sort one ⟨rfl,rfl⟩))
    (.abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)) (by decide) ⟨rfl,rfl⟩)

private def minorInferred : Expr := .pi fieldTy (.pi tagE (.pi hypTy (.sort one)))

private theorem checkMinor : Core.Check before.1 before.2 minorE minorInferred := by
  have hypC : Core.Check before.1 before.2 hypTy (.sort two) :=
    piCheck (Γ := before) (w := two) checkTag (baseFull (.check_sort one ⟨rfl,rfl⟩))
      (.limax_pos _ _ _ rfl (.lmax_explicit _ _ 1 2
        (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))
        (.loffset_succ _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h)))))) rfl
  have app : Core.Check before.1 before.2 (.app (.fvar 1 hypTy) (.fvar 0 tagE)) (.sort one) :=
    appCheck (Γ := before) (B := .sort one) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have inner : Core.Check before.1 before.2 (.lam hypTy (.app (.bvar 0) (.fvar 0 tagE)))
      (.pi hypTy (.sort one)) :=
    lamCheckRed (b := .app (.bvar 0) (.fvar 0 tagE)) hypC (.inl rfl) app trivial (by decide) (by decide) ⟨rfl,rfl⟩
  have middle : Core.Check before.1 before.2 (.lam tagE (.lam hypTy (.app (.bvar 0) (.bvar 1))))
      (.pi tagE (.pi hypTy (.sort one))) :=
    lamCheckRed (b := .lam hypTy (.app (.bvar 0) (.bvar 1))) checkTag (.inl rfl) inner (by simp [Example.agrees,hypTy,tagE]) (by decide) (by decide) ⟨rfl,rfl⟩
  exact lamCheckRed (b := .lam tagE (.lam hypTy (.app (.bvar 0) (.bvar 1)))) checkField (.inl rfl) middle (by simp [Example.agrees,hypTy,tagE]) (by decide) (by decide) ⟨rfl,rfl⟩

/-- The recursor type at universe two. -/
private def recTwo : Expr :=
  .pi (.pi treeE (.sort two))
    (.pi (.pi fieldTy (.pi tagE (.pi (.pi tagE (.app (.bvar 3) (.app (.bvar 2) (.bvar 0))))
        (.app (.bvar 3) (.app (.app nodeE (.bvar 2)) (.bvar 1))))))
      (.pi treeE (.app (.bvar 2) (.bvar 0))))

private theorem recLevels : LInstS recType [two] recTwo := by
  show LInstS (.pi (.pi (.const 4 []) (.sort (.param 0))) _) [two] _
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl

private theorem checkRec : Core.Check before.1 before.2 recE recTwo :=
  baseFull (.check_const 6 1 0 _ _ _ rfl typedRec recLevels ⟨rfl,rfl⟩)

/-- The minor's inferred type converts to the one the recursor expects. -/
private theorem minorConversion :
    Core.DefEq before.1 before.2 minorInferred
      (.pi fieldTy (.pi tagE (.pi (.pi tagE (.app motiveE (.app (.bvar 2) (.bvar 0))))
        (.app motiveE (.app (.app nodeE (.bvar 2)) (.bvar 1)))))) true := by
  let f := Expr.fvar 0 fieldTy
  let a := Expr.fvar 1 tagE
  have dom : Core.DefEq before.1 before.2 hypTy (.pi tagE (.app motiveE (.app f (.bvar 0)))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => toMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
  have third : Core.DefEq before.1 before.2 (.pi hypTy (.sort one))
      (.pi (.pi tagE (.app motiveE (.app f (.bvar 0)))) (.app motiveE (.app (.app nodeE f) a))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun _ => dom) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
  have second : Core.DefEq before.1 before.2 (.pi tagE (.pi hypTy (.sort one)))
      (.pi tagE (.pi (.pi tagE (.app motiveE (.app f (.bvar 0))))
        (.app motiveE (.app (.app nodeE f) (.bvar 1))))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => third) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => second) ⟨rfl,rfl,.inr rfl⟩)

/-- A recursor call at a tree-typed major. -/
private theorem checkCall {M : Expr} (major : Core.Check before.1 before.2 M treeE) (lc : M.lbr = 0) :
    Core.Check before.1 before.2 (apps recE [motiveE,minorE,M]) (.app motiveE M) := by
  have f := appCheck (Γ := before) checkRec checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check before.1 before.2 (.app (.app recE motiveE) minorE)
      (.pi treeE (.app motiveE (.bvar 0))) :=
    baseFull (.check_app _ _ _ _ _ _ _ f (.inl rfl) checkMinor (fun _ => minorConversion)
      (plugCorrect _ rfl _ 0 (by decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := before) g major lc (by decide)
    ⟨by simp [Expr.lbr,lc]; decide,by simp [plug,Expr.lbr,lc,motiveE,treeE]⟩


private theorem checkF0 : Core.Check before.1 before.2 f0 fieldTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem checkNodeApp : Core.Check before.1 before.2 (apps nodeE [f0,leftE]) treeE :=
  appCheck (Γ := before) (B := treeE)
    (appCheck (Γ := before) (B := .pi tagE treeE) checkNode checkF0 rfl (by decide) ⟨rfl,rfl⟩)
    checkLeft rfl (by decide) ⟨rfl,rfl⟩

private theorem checkFieldApp : Core.Check before.1 before.2 (.app f0 leftE) treeE :=
  appCheck (Γ := before) (B := treeE) checkF0 checkLeft rfl (by decide) ⟨rfl,rfl⟩

private theorem checkCompute :
    Core.Check before.1 before.2 (compute f0) (.app motiveE (apps nodeE [f0,leftE])) :=
  checkCall checkNodeApp rfl

private theorem checkRecur : Core.Check before.1 before.2 (recur f0) (.app motiveE (.app f0 leftE)) :=
  checkCall checkFieldApp rfl

/-- The declared type is a type in Sort 1. -/
theorem typeSort : HasSort before typeE one := by
  have inner : Core.Check before.1 before.2 (.pi (compute f0) (recur f0)) (.sort one) :=
    piCheckRed (B := recur f0) checkCompute (.inr (motiveRed rfl)) checkRecur (.inr (motiveRed rfl))
      (.limax_same _) (by decide) (by decide)
  exact ⟨_,piCheckRed (A := fieldTy) (B := .pi (compute (.bvar 0)) (recur (.bvar 1))) checkField (.inl rfl)
    inner (.inl rfl) (.limax_same _) (by decide) (by decide),.inl rfl⟩

def bodyType : Expr := .pi fieldTy (.pi (compute (.bvar 0)) (compute (.bvar 1)))

theorem checkBody : Core.Check before.1 before.2 bodyE bodyType := by
  have inner : Core.Check before.1 before.2 (.lam (compute f0) (.bvar 0)) (.pi (compute f0) (compute f0)) :=
    lamCheckRed (b := .bvar 0) checkCompute (.inr (motiveRed rfl)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
      (by simp [Example.agrees,compute,recE,motiveE,minorE,apps,nodeE,leftE,f0,Expr.fvb,fieldTy,tagE,treeE,hypTy]) (by decide) (by decide) ⟨rfl,rfl⟩
  exact lamCheckRed (b := .lam (compute (.bvar 0)) (.bvar 0)) checkField (.inl rfl) inner
    (by simp [Example.agrees,compute,recE,motiveE,minorE,apps,nodeE,leftE,f0,Expr.fvb,fieldTy,tagE,treeE,hypTy]) (by decide) (by decide) ⟨rfl,rfl⟩

/-! The tree equation fires on `node f left`. Four beta steps enter the
branch, three enter the minor, and the last applies the recursive hypothesis. -/

private def motiveTwo : Expr := .pi treeE (.sort two)
private def minorTypeE : Expr :=
  .pi fieldTy (.pi tagE (.pi (.pi tagE (.app (.bvar 3) (.app (.bvar 2) (.bvar 0))))
    (.app (.bvar 3) (.app (.app nodeE (.bvar 2)) (.bvar 1)))))
private def rhsTwo : Expr :=
  .lam motiveTwo (.lam minorTypeE (.lam fieldTy (.lam tagE
    (apps (.bvar 2) [.bvar 1,.bvar 0,.lam tagE (apps (.const 6 [two]) [.bvar 4,.bvar 3,.app (.bvar 2) (.bvar 0)])]))))

private theorem rhsLevels : LInstS rhs [two] rhsTwo := by
  show LInstS (.lam (.pi (.const 4 []) (.sort (.param 0))) _) [two] _
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_

private def row : RecursorRows.Row :=
  ⟨6,5,0,0,[two],[],[motiveE,minorE],[],[],apps nodeE [f0,leftE],apps nodeE [f0,leftE],[],[f0,leftE],
    rhs,rhsTwo⟩

local macro "treeIota" : tactic => `(tactic| (
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨rfl,rfl,spine _ _ _,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 5 [] [f0,leftE]
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,ctor,rfl,rfl,rfl,rfl,rfl⟩,rhsLevels,rfl⟩
  · left
    refine ⟨4,0,0,0,0,0,recType,.app (.bvar 2) (.bvar 0),.sort one,one,
      .inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩,
      ?_,?_,?_,.pi_tail_nil _,.lp_succ _⟩
    · first | exact typedRec | exact .inl typedRec
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · first | exact typedTree | exact .inl typedTree
  · exact ⟨rfl,rfl⟩))

private theorem fireBefore :
    Core.Red before.1 before.2 (compute f0) (apps rhsTwo [motiveE,minorE,f0,leftE]) := by
  treeIota

theorem reduceBefore : Core.Red before.1 before.2 (compute f0) (recur f0) :=
  baseFull (.red_trans _ _ _ fireBefore (Recursive.betaChainRow (k := 7) rfl rfl) ⟨rfl,rfl⟩)


/-- The recursor call at the stuck major `f left` is normal. -/
private theorem stuckRecur : Core.Recursive.Stuck (Core.Recursive.Full before.1 before.2) (recur f0) true := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.one,.stuck_rec_one (recur f0) (.app f0 leftE) (.app f0 leftE) treeE treeE treeE 6 4 0 0 5 2 0 1
    ⟨rfl,[two],[motiveE,minorE,.app f0 leftE],[motiveE,minorE],[],[],0,spine 6 [two] _,rfl,rfl,
      .inr ⟨member,.head _,rfl,rfl,rfl⟩,rfl,.inl rfl⟩
    (baseFull (.stuck_fvar _ _ 0 [leftE] rfl
      (.spine_app f0 leftE _ [] (.spine_head _ (fun _ _ h => nomatch h)))))
    ⟨treeE,[],[],appInfer (Γ := before) (x := leftE) (B := treeE) (baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩))
      rfl (by decide) ⟨rfl,rfl⟩,.inl rfl,spine 4 [] [],rfl,rfl,.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩⟩
    (.inr ⟨member,.head _,ctor,rfl,rfl,rfl⟩) rfl (.inr ⟨member,.head _,ctor,.head _,rfl,rfl,rfl⟩)
    (by decide) (fun h => absurd h.2 (by decide)) (fun _ => rfl) (.inl rfl) (fun h => absurd h.2 (by decide))⟩

/-- The equation reaches the recursive call, which is normal, so the two calls convert. -/
private theorem callConversion : Core.DefEq before.1 before.2 (compute f0) (recur f0) false :=
  baseFull (.defeq_red_ev _ _ _ (recur f0) (recur f0) treeE treeE treeE one false false false false
    reduceBefore (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h) (fun h => (h ⟨rfl,rfl⟩).elim)
    (.inl rfl) (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩)
    (fun _ => baseFull (.normal_stuck _ 2 true (.inr rfl) stuckRecur))
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inl rfl⟩)

theorem bodyConversion : Converts before bodyType typeE := by
  have mid : Core.DefEq before.1 before.2 (.pi (compute f0) (compute f0)) (.pi (compute f0) (recur f0)) false :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 false false (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => callConversion) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun h => (h rfl).elim) (by decide) (by decide)
    (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide)) (fun _ => mid) ⟨rfl,rfl,.inl rfl⟩))

/-! Admission of Choice, the tree, and the definition. -/

abbrev tagBlock := Example.Enumeration.block

theorem reachesTree : Admits [.family block,.family tagBlock] before :=
  Admits.family priorAdmitted Example.FunctionTreeAfter.freshEntries Example.FunctionTreeAfter.newNames
    Example.FunctionTreeAfter.authentic
    (.recursive member Example.FunctionTreeAfter.recursiveCertificate Example.FunctionTreeAfter.indexNames
      Example.FunctionTreeAfter.declNames Example.FunctionTreeAfter.recName Example.FunctionTreeAfter.types
      Example.FunctionTreeAfter.bodies)

private theorem freshSeven : Fresh before 7 := by
  rintro n t q ((old | ⟨e,he,eq,_,_⟩) | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> cases eq

private theorem newNamesPoint : NewNames [.family block,.family tagBlock] (.point point) := by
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

theorem pointStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical [.family block,.family tagBlock]) p = true)
    before point after := by
  refine .admit freshSeven (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one typeSort ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,bodyConversion⟩
  · intro v bad; cases bad

theorem reachesPoint : Admits [.point point,.family block,.family tagBlock] after :=
  .point reachesTree newNamesPoint pointStep

private theorem fireAfter :
    Core.Red after.1 after.2 (compute f0) (apps rhsTwo [motiveE,minorE,f0,leftE]) := by
  treeIota

theorem reduceAfter : Core.Red after.1 after.2 (compute f0) (recur f0) :=
  baseFull (.red_trans _ _ _ fireAfter (Recursive.betaChainRow (k := 7) rfl rfl) ⟨rfl,rfl⟩)

theorem covered : ∀ d ∈ [Declaration.point point,.family block,.family tagBlock], Covered d := by
  intro d hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · refine .inl fun e he => ?_
    change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · exact .inl Enumeration.unprotected

end VLean.TermAdmission.FunctionFieldElimination

namespace VLean.TermAdmission.FunctionFieldElimination
open Core Core.Admission CoreSoundness

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let tag : Expr := .const 0 []
    let left : Expr := .const 1 []
    let tree : Expr := .const 4 []
    let fieldType : Expr := .pi tag tree
    let motive : Expr := .lam tree (.sort (.succ .zero))
    let minor : Expr := .lam fieldType (.lam tag
      (.lam (.pi tag (.sort (.succ .zero))) (.app (.bvar 0) (.bvar 1))))
    let recursor : Expr := .const 6 [.succ (.succ .zero)]
    let compute (f : Expr) := Families.apps recursor
      [motive,minor,Families.apps (.const 5 []) [f,left]]
    let recur (f : Expr) := Families.apps recursor [motive,minor,.app f left]
    let type : Expr := .pi fieldType (.pi (compute (.bvar 0)) (recur (.bvar 1)))
    let body : Expr := .lam fieldType (.lam (compute (.bvar 0)) (.bvar 0))
    let declaration : Point := ⟨7,.str .anonymous "treeFieldId",0,type,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (tagBlock b : Families.Block)
      (tagMember m : Families.Member) (tagLeft tagRight ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family tagBlock] ∧
      tagBlock.members = [tagMember] ∧ tagMember.ctors = [tagLeft,tagRight] ∧
      tagMember.former.index = 0 ∧ tagMember.former.type = .sort (.succ .zero) ∧
      tagLeft.index = 1 ∧ tagRight.index = 2 ∧ tagLeft.type = tag ∧ tagRight.type = tag ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ b.recursive = true ∧
      m.former.index = 4 ∧ m.former.type = .sort (.succ .zero) ∧
      m.recursor.index = 6 ∧ ctor.index = 5 ∧
      ctor.type = .pi fieldType (.pi tag tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 (compute (.fvar 0 fieldType)) (recur (.fvar 0 fieldType)) :=
  ⟨after,⟨_,reachesPoint⟩,tagBlock,Families.Example.FunctionTreeAfter.block,
    Families.Example.Enumeration.member,Families.Example.FunctionTreeAfter.member,
    Families.Example.Enumeration.leftCtor,Families.Example.Enumeration.rightCtor,
    Families.Example.FunctionTreeAfter.ctor,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,covered,trivial,reduceAfter⟩

end VLean.TermAdmission.FunctionFieldElimination
