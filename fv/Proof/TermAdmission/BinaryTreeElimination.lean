import Proof.TermAdmission.BinaryTreeEliminationFamily
import Proof.CoreSoundness.IotaWitness
import Spec.TermAdmission.Semantics

set_option autoImplicit false

/- The binary tree under an unreserved root, then a definition whose declared
type eliminates `node leaf (node leaf leaf)` into Sort 1. The minor sends
`node l r` with hypotheses `a` and `b` to `a → b`, so the node equation yields
`call leaf → call (node leaf leaf)`: the left recursive call is the domain and
the right one the codomain. The two calls reduce to different types, so both
calls are needed and their order is visible. The value `fun x y => x` checks
against the fully reduced type `Prop → Prop → Prop`. -/
namespace VLean.TermAdmission.BinaryTreeElimination
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck agrees bind bindCorrect)
open Core.Families.Example.BinaryTree (block member leafCtor nodeCtor recType leafBody nodeBody familyStep entries)
open CoreSoundness.IotaWitness (spine)

abbrev roles := Reserved.roles (canonical [])
abbrev annotations := Reserved.annotations (canonical [])
abbrev before := published roles empty block

theorem unprotected : ∀ e ∈ block.entries, e.constant.name ∉ Reserved.protectedNames := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem annotationZero : annotations 0 = none := by decide

theorem reachesFamily : Admits [.family block] before :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (unprotected e mem pin).elim) (familyStep annotationZero)

def one : Level := .succ .zero
def two : Level := .succ one
def prop := Expr.sort .zero
def treeE := Expr.const 0 []
def leafE := Expr.const 1 []
def nodeE (a b : Expr) := apps (.const 2 []) [a,b]
def motiveE := Expr.lam treeE (.sort one)
def minorE := Expr.lam treeE (.lam treeE (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
def arguments := [motiveE,prop,minorE]
def recursor := Expr.const 3 [two]
def call (major : Expr) := apps recursor (arguments ++ [major])
def rightE := nodeE leafE leafE
def majorE := nodeE leafE rightE
def computed := call majorE
def value := Expr.lam prop (.lam prop (.bvar 1))
def valueType := Expr.pi prop (.pi prop prop)
def declaration : Point := ⟨4,.str .anonymous "treeFoldType",0,computed,.definition value⟩

/-! Universe instances of the stored recursor type and equations at `[two]`. -/

def motiveInst := Expr.pi treeE (.sort two)
def leafMinorInst := Expr.app (.bvar 0) leafE
def nodeMinorInst := Expr.pi treeE (.pi treeE (.pi (.app (.bvar 3) (.bvar 1)) (.pi (.app (.bvar 4) (.bvar 1))
  (.app (.bvar 5) (nodeE (.bvar 3) (.bvar 2))))))
def recInst := Expr.pi motiveInst (.pi leafMinorInst (.pi nodeMinorInst (.pi treeE (.app (.bvar 3) (.bvar 0)))))
def wrapInst (body : Expr) := Expr.lam motiveInst (.lam leafMinorInst (.lam nodeMinorInst body))
def leafRhsInst := wrapInst (.bvar 1)
def nodeRhsInst := wrapInst (.lam treeE (.lam treeE (apps (.bvar 2) [.bvar 1,.bvar 0,
  apps recursor [.bvar 4,.bvar 3,.bvar 2,.bvar 1],apps recursor [.bvar 4,.bvar 3,.bvar 2,.bvar 0]])))

local macro "treeLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem substRec : LInstS recType [two] recInst := by treeLevels
theorem substLeafRhs : LInstS leafBody [two] leafRhsInst := by treeLevels
theorem substNodeRhs : LInstS nodeBody [two] nodeRhsInst := by treeLevels

/-! Typing in the context after the family. -/

theorem typedTree : before.1.constType 0 0 (.sort one) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem typedLeaf : before.1.constType 1 0 treeE 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem typedNode : before.1.constType 2 0 (.pi treeE (.pi treeE treeE)) 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
theorem typedRec : before.1.constType 3 1 recType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

theorem fixedConst {i : Nat} {t : Expr} (hit : before.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check before.1 before.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

theorem lamCheck {D b T : Expr} {d : Nat} {l : Level}
    (dom : Core.Check before.1 before.2 D (.sort l))
    (opened : Core.Check before.1 before.2 (plug [.fvar d D] 0 b) T)
    (fresh : (Expr.lam D b).fvb ≤ d) (closed : closedPair (.lam D b) (.pi D (bind d 0 T)))
    (scope : agrees d D T) (bound : (bind d 0 T).fvb ≤ d) :
    Core.Check before.1 before.2 (.lam D b) (.pi D (bind d 0 T)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ _ fresh (plugCorrect _ rfl _ _
    (by have h := closed.1; change max D.lbr (b.lbr-1) = 0 at h; simp; omega))
    dom (.inl rfl) opened (bindCorrect _ _ _ _ scope) bound closed)

theorem checkProp : Core.Check before.1 before.2 prop (.sort one) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
theorem checkSortOne : Core.Check before.1 before.2 (.sort one) (.sort two) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
theorem checkTree : Core.Check before.1 before.2 treeE (.sort one) := fixedConst typedTree rfl rfl rfl
theorem checkLeaf : Core.Check before.1 before.2 leafE treeE := fixedConst typedLeaf rfl rfl rfl

theorem checkNode {a b : Expr} (ca : Core.Check before.1 before.2 a treeE)
    (cb : Core.Check before.1 before.2 b treeE) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.Check before.1 before.2 (nodeE a b) treeE := by
  have f := appCheck (Γ := before) (B := .pi treeE treeE) (fixedConst typedNode rfl rfl rfl) ca la
    (by decide) ⟨by simp [Expr.lbr,la],rfl⟩
  exact appCheck (Γ := before) (B := treeE) f cb lb (by decide) ⟨by simp [Expr.lbr,la,lb],rfl⟩

theorem checkMajor : Core.Check before.1 before.2 majorE treeE :=
  checkNode checkLeaf (checkNode checkLeaf checkLeaf rfl rfl) rfl rfl

theorem checkMotive : Core.Check before.1 before.2 motiveE motiveInst :=
  lamCheck (d := 0) (b := .sort one) (T := .sort two) checkTree checkSortOne (by decide) ⟨rfl,rfl⟩
    trivial (by decide)

theorem motiveRed {G : Context} {x : Expr} (lc : x.lbr = 0) :
    Core.Red G.1 G.2 (.app motiveE x) (.sort one) :=
  Recursive.beta lc (b := .sort one) (by decide) ⟨lc,rfl⟩

theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq before.1 before.2 (.sort one) (.app motiveE x) true := by
  have forward : Core.DefEq before.1 before.2 (.app motiveE x) (.sort one) true :=
    baseFull (.defeq_red _ _ _ true true false (motiveRed lc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨lc,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,lc,.inr rfl⟩)

def minorType := Expr.pi treeE (.pi treeE (.pi (.sort one) (.pi (.sort one) (.sort one))))
def minorExpected := Expr.pi treeE (.pi treeE (.pi (.app motiveE (.bvar 1)) (.pi (.app motiveE (.bvar 1))
  (.app motiveE (nodeE (.bvar 3) (.bvar 2))))))

theorem checkMinor : Core.Check before.1 before.2 minorE minorType := by
  let a := Expr.fvar 2 (.sort one)
  let b := Expr.fvar 3 (.sort one)
  have arrow : Core.Check before.1 before.2 (.pi a b) (.sort one) :=
    piCheck (Γ := before) (A := a) (B := b) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.limax_same _) rfl
  have i4 : Core.Check before.1 before.2 (.lam (.sort one) (.pi a (.bvar 1))) (.pi (.sort one) (.sort one)) :=
    lamCheck (d := 3) (b := .pi a (.bvar 1)) (T := .sort one) checkSortOne arrow (by decide) ⟨rfl,rfl⟩
      trivial (by decide)
  have i3 : Core.Check before.1 before.2 (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1))))
      (.pi (.sort one) (.pi (.sort one) (.sort one))) :=
    lamCheck (d := 2) (b := .lam (.sort one) (.pi (.bvar 1) (.bvar 1))) (T := .pi (.sort one) (.sort one))
      checkSortOne i4 (by decide) ⟨rfl,rfl⟩ (by simp [agrees]) (by decide)
  have i2 : Core.Check before.1 before.2
      (.lam treeE (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
      (.pi treeE (.pi (.sort one) (.pi (.sort one) (.sort one)))) :=
    lamCheck (d := 1) (b := .lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1))))
      (T := .pi (.sort one) (.pi (.sort one) (.sort one))) checkTree i3 (by decide) ⟨rfl,rfl⟩
      (by simp [agrees]) (by decide)
  exact lamCheck (d := 0) (b := .lam treeE (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
    (T := .pi treeE (.pi (.sort one) (.pi (.sort one) (.sort one)))) checkTree i2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,treeE]) (by decide)

theorem minorConversion : Core.DefEq before.1 before.2 minorType minorExpected true := by
  let l := Expr.fvar 0 treeE
  let r := Expr.fvar 1 treeE
  have inner : Core.DefEq before.1 before.2 (.pi (.sort one) (.sort one))
      (.pi (.app motiveE r) (.app motiveE (nodeE l r))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 3 true true (fun _ => toMotive rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
  have hyps : Core.DefEq before.1 before.2 (.pi (.sort one) (.pi (.sort one) (.sort one)))
      (.pi (.app motiveE l) (.pi (.app motiveE r) (.app motiveE (nodeE l r)))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun _ => toMotive rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)
  have mid : Core.DefEq before.1 before.2 (.pi treeE (.pi (.sort one) (.pi (.sort one) (.sort one))))
      (.pi treeE (.pi (.app motiveE l) (.pi (.app motiveE (.bvar 1))
        (.app motiveE (nodeE l (.bvar 2)))))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => hyps) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => mid) ⟨rfl,rfl,.inr rfl⟩)

theorem checkComputed : Core.Check before.1 before.2 computed (.app motiveE majorE) := by
  have start : Core.Check before.1 before.2 recursor recInst :=
    baseFull (.check_const _ _ _ _ _ _ rfl typedRec substRec ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before)
    (B := .pi leafMinorInst (.pi nodeMinorInst (.pi treeE (.app (.bvar 3) (.bvar 0)))))
    start checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have n : Core.Check before.1 before.2 (apps recursor [motiveE,prop])
      (.pi minorExpected (.pi treeE (.app motiveE (.bvar 0)))) :=
    baseFull (.check_app _ _ _ _ _ _ _ f (.inl rfl) checkProp (fun _ => toMotive rfl)
      (plugCorrect _ rfl _ _ (by decide)) ⟨rfl,rfl⟩)
  have m : Core.Check before.1 before.2 (apps recursor arguments) (.pi treeE (.app motiveE (.bvar 0))) :=
    baseFull (.check_app _ _ _ _ _ _ _ n (.inl rfl) checkMinor (fun _ => minorConversion)
      (plugCorrect _ rfl _ _ (by decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := before) (A := treeE) (B := .app motiveE (.bvar 0)) m checkMajor rfl (by decide)
    ⟨rfl,rfl⟩

theorem computedSort : HasSort before computed one := ⟨_,checkComputed,.inr (motiveRed rfl)⟩

theorem checkValue : Core.Check before.1 before.2 value valueType := by
  have inner : Core.Check before.1 before.2 (.lam prop (.fvar 0 prop)) (.pi prop prop) :=
    lamCheck (d := 1) (b := .fvar 0 prop) (T := prop) checkProp
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (d := 0) (b := .lam prop (.bvar 1)) (T := .pi prop prop) checkProp inner (by decide)
    ⟨rfl,rfl⟩ (by simp [agrees,prop]) (by decide)

/-! Iota for the two equations, in any context keeping the family facts. -/

def nodeRow (a b : Expr) : RecursorRows.Row :=
  ⟨3,2,0,1,[two],[],arguments,[],[],nodeE a b,nodeE a b,[],[a,b],nodeBody,nodeRhsInst⟩
def leafRow : RecursorRows.Row :=
  ⟨3,1,0,0,[two],[],arguments,[],[],leafE,leafE,[],[],leafBody,leafRhsInst⟩

/-- Iota at row `w` for constructor `c` at position `pos` in the member,
whose recursor spine is `sp` and constructor spine is `cs`. -/
local macro "treeIota" w:term:max c:term:max j:term:max pos:term:max sp:term:max cs:term:max : tactic => `(tactic| (
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ $w
  · exact ⟨rfl,rfl,$sp,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact $cs
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,$c,rfl,rfl,rfl,rfl,rfl⟩,by treeLevels,rfl⟩
  · left
    refine ⟨0,$j,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort one,one,
      .inr ⟨member,.head _,$c,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,$c,$pos,rfl,rfl,rfl⟩,
      ?_,?_,?_,?_,.lp_succ _⟩
    · first | exact typedRec | exact .inl typedRec
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · first | exact .inl typedTree | exact typedTree
    · exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩))

local macro "fireNode" a:term:max b:term:max : tactic => `(tactic|
  treeIota (nodeRow $a $b) nodeCtor 1 (.tail _ (.head _))
    (spine 3 [two] [motiveE,prop,minorE,nodeE $a $b]) (spine 2 [] [$a,$b]))

local macro "fireLeaf" : tactic => `(tactic|
  treeIota leafRow leafCtor 0 (.head _) (spine 3 [two] [motiveE,prop,minorE,leafE]) (spine 1 [] []))

theorem majorFires : Core.Red before.1 before.2 computed (apps nodeRhsInst (arguments ++ [leafE,rightE])) := by
  fireNode leafE rightE

theorem rightFires : Core.Red before.1 before.2 (call rightE)
    (apps nodeRhsInst (arguments ++ [leafE,leafE])) := by
  fireNode leafE leafE

theorem leafFires : Core.Red before.1 before.2 (call leafE) (apps leafRhsInst arguments) := by
  fireLeaf

theorem majorReduces : Core.Red before.1 before.2 computed (.pi (call leafE) (call rightE)) :=
  baseFull (.red_trans _ _ _ majorFires (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem rightReduces : Core.Red before.1 before.2 (call rightE) (.pi (call leafE) (call leafE)) :=
  baseFull (.red_trans _ _ _ rightFires (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem leafReduces : Core.Red before.1 before.2 (call leafE) prop :=
  baseFull (.red_trans _ _ _ leafFires (Recursive.betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩)

/-! Conversion of the value's type to the declared type. -/

theorem leafConverts : Core.DefEq before.1 before.2 (call leafE) prop false :=
  baseFull (.defeq_red _ _ _ false false false leafReduces (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl,.inl rfl⟩)

theorem leafArrowConverts :
    Core.DefEq before.1 before.2 (.pi (call leafE) (call leafE)) (.pi prop prop) false :=
  baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun _ => leafConverts) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
    (fun _ => leafConverts) ⟨rfl,rfl,.inl rfl⟩)

theorem rightConverts : Core.DefEq before.1 before.2 (call rightE) (.pi prop prop) false :=
  baseFull (.defeq_red _ _ _ false false true rightReduces (fun _ => leafArrowConverts)
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inl rfl⟩)

theorem computedConverts : Core.DefEq before.1 before.2 computed valueType false := by
  have arrow : Core.DefEq before.1 before.2 (.pi (call leafE) (call rightE)) valueType false :=
    baseFull (.defeq_pi _ _ _ _ _ _ 0 false false (fun _ => leafConverts) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => rightConverts) ⟨rfl,rfl,.inl rfl⟩)
  exact baseFull (.defeq_red _ _ _ false false true majorReduces (fun _ => arrow)
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inl rfl⟩)

theorem bodyConversion : Converts before valueType computed :=
  .inr (baseFull (.defeq_symm _ _ false false computedConverts ⟨rfl,rfl,.inl rfl⟩))

/-! Admission of the definition. -/

abbrev after := publishPoint before declaration

theorem freshFour : Fresh before 4 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq

theorem pointStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before declaration after := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ one computedSort ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkValue,bodyConversion⟩
  · intro v bad; cases bad

theorem newNames : NewNames [.family block] (.point declaration) := by
  intro c hc prev hp old ho
  obtain rfl : c = (declaration.index,declaration.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem reaches : Admits [.point declaration,.family block] after :=
  .point reachesFamily newNames pointStep

/-! The same reductions after the definition. -/

theorem majorFiresAfter : Core.Red after.1 after.2 computed (apps nodeRhsInst (arguments ++ [leafE,rightE])) := by
  fireNode leafE rightE

theorem rightFiresAfter : Core.Red after.1 after.2 (call rightE)
    (apps nodeRhsInst (arguments ++ [leafE,leafE])) := by
  fireNode leafE leafE

theorem leafFiresAfter : Core.Red after.1 after.2 (call leafE) (apps leafRhsInst arguments) := by
  fireLeaf

theorem majorReducesAfter : Core.Red after.1 after.2 computed (.pi (call leafE) (call rightE)) :=
  baseFull (.red_trans _ _ _ majorFiresAfter (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem rightReducesAfter : Core.Red after.1 after.2 (call rightE) (.pi (call leafE) (call leafE)) :=
  baseFull (.red_trans _ _ _ rightFiresAfter (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem leafReducesAfter : Core.Red after.1 after.2 (call leafE) prop :=
  baseFull (.red_trans _ _ _ leafFiresAfter (Recursive.betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩)

theorem covered : ∀ d ∈ [Declaration.point declaration,.family block], Covered d := by
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inl unprotected

end VLean.TermAdmission.BinaryTreeElimination

namespace VLean.TermAdmission.BinaryTreeElimination
open Core Core.Admission
open Core.Families.Example.BinaryTree (block member leafCtor nodeCtor)

/-- A binary tree's node equation supplies two recursive calls as the
domain and codomain of a computed function type used in admission. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let tree : Expr := .const 0 []
    let leaf : Expr := .const 1 []
    let node (a b : Expr) := Families.apps (.const 2 []) [a,b]
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let motive : Expr := .lam tree (.sort one)
    let minor : Expr := .lam tree (.lam tree (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
    let call (major : Expr) := Families.apps (.const 3 [.succ one]) [motive,prop,minor,major]
    let right : Expr := node leaf leaf
    let computed : Expr := call (node leaf right)
    let declaration : Point := ⟨4,.str .anonymous "treeFoldType",0,computed,.definition
      (.lam prop (.lam prop (.bvar 1)))⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (tip branch : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [tip,branch] ∧ m.numIndices = 0 ∧
      m.former.index = 0 ∧ tip.index = 1 ∧ branch.index = 2 ∧ m.recursor.index = 3 ∧
      tip.numFields = 0 ∧ branch.numFields = 2 ∧
      m.former.type = .sort one ∧ tip.type = tree ∧ branch.type = .pi tree (.pi tree tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed (.pi (call leaf) (call right)) ∧
      Core.Red Γ.1 Γ.2 (call leaf) prop ∧
      Core.Red Γ.1 Γ.2 (call right) (.pi (call leaf) (call leaf)) := by
  intro tree leaf node prop one motive minor call right computed declaration
  exact ⟨after,⟨_,reaches⟩,block,member,leafCtor,nodeCtor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,covered,trivial,majorReducesAfter,leafReducesAfter,rightReducesAfter⟩

end VLean.TermAdmission.BinaryTreeElimination
