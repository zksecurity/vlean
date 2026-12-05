import Proof.Families.ListExample
import Proof.CoreSoundness.IotaWitness
import Spec.TermAdmission.Semantics

set_option autoImplicit false

/- A List-shaped family under an unreserved root, then a definition whose
declared type eliminates `cons Prop (∀ p : Prop, p) nil` into Sort 1. The cons
equation reaches the recursive call on nil, and the nil equation reaches Prop.
Slots: 0 the former, 1 nil, 2 cons, 3 the recursor, 4 the definition. -/
namespace VLean.TermAdmission.UserListElimination
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck agrees bind bindCorrect)
open Core.Families.Example.ListFamily (blockAt memberAt nilCtorAt consCtorAt certificateAt typeBoundsAt
  ruleBoundsAt formerType nilDeclType consDeclType recursorType nilBody consBody)
open CoreSoundness.IotaWitness (spine)

def root : ConLeche.Name := .str .anonymous "UserList"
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
  .recursive member (certificateAt (by decide)) (by decide) (by decide) rfl (typeBoundsAt root)
    (ruleBoundsAt root)

theorem reachesFamily : Admits [.family block] before :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
    (fun e mem pin => (unprotected e mem pin).elim) familyStep

def one : Level := .succ .zero
def two : Level := .succ one
def prop := Expr.sort .zero
def point := Expr.pi prop (.bvar 0)
def listOf (x : Expr) := Expr.app (.const 0 [.zero]) x
def listType := listOf prop
def nilE := Expr.app (.const 1 [.zero]) prop
def C := Expr.const 2 [.zero]
def consE := apps C [prop,point,nilE]
def motive := Expr.lam listType (.sort one)
def minor := Expr.lam prop (.lam listType (.lam (.sort one) (.bvar 0)))
def arguments := [prop,motive,prop,minor]
def recursor := Expr.const 3 [two,.zero]
def computed := apps recursor (arguments ++ [consE])
def recursiveCall := apps recursor (arguments ++ [nilE])
def declaration : Point := ⟨4,.str .anonymous "listFoldType",0,computed,.definition point⟩

/-! Universe instances of the stored types and equations at `[two,zero]`. -/

def motiveInst := Expr.pi (listOf (.bvar 0)) (.sort two)
def nilMinorInst := Expr.app (.bvar 0) (.app (.const 1 [.zero]) (.bvar 1))
def consMinorInst := Expr.pi (.bvar 2) (.pi (listOf (.bvar 3)) (.pi (.app (.bvar 3) (.bvar 0))
  (.app (.bvar 4) (apps C [.bvar 5,.bvar 2,.bvar 1]))))
def recInst := Expr.pi (.sort one) (.pi motiveInst (.pi nilMinorInst (.pi consMinorInst
  (.pi (listOf (.bvar 3)) (.app (.bvar 3) (.bvar 0))))))
def formerInst := Expr.pi (.sort one) (.sort one)
def nilInst := Expr.pi (.sort one) (listOf (.bvar 0))
def consInst := Expr.pi (.sort one) (.pi (.bvar 0) (.pi (listOf (.bvar 1)) (listOf (.bvar 2))))
def wrapInst (body : Expr) := Expr.lam (.sort one) (.lam motiveInst (.lam nilMinorInst (.lam consMinorInst body)))
def nilRhsInst := wrapInst (.bvar 1)
def consRhsInst := wrapInst (.lam (.bvar 3) (.lam (listOf (.bvar 4))
  (apps (.bvar 2) [.bvar 1,.bvar 0,apps recursor [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]])))

local macro "listLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem substRec : LInstS recursorType [two,.zero] recInst := by listLevels
theorem substFormer : LInstS formerType [.zero] formerInst := by listLevels
theorem substNil : LInstS nilDeclType [.zero] nilInst := by listLevels
theorem substCons : LInstS consDeclType [.zero] consInst := by listLevels
theorem substNilRhs : LInstS nilBody [two,.zero] nilRhsInst := by listLevels
theorem substConsRhs : LInstS consBody [two,.zero] consRhsInst := by listLevels

/-! Typing in the context after the family. -/

theorem typedFormer : before.1.constType 0 1 formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem typedNil : before.1.constType 1 1 nilDeclType 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem typedCons : before.1.constType 2 1 consDeclType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
theorem typedRec : before.1.constType 3 2 recursorType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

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

theorem checkPoint : Core.Check before.1 before.2 point prop :=
  piCheck (Γ := before) (A := prop) (B := .bvar 0) checkProp
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.limax_zero_r _) rfl

theorem checkListType : Core.Check before.1 before.2 listType (.sort one) :=
  appCheck (Γ := before) (B := .sort one)
    (baseFull (.check_const _ _ _ _ _ _ rfl typedFormer substFormer ⟨rfl,rfl⟩)) checkProp rfl (by decide) ⟨rfl,rfl⟩

theorem checkNil : Core.Check before.1 before.2 nilE listType :=
  appCheck (Γ := before) (B := listOf (.bvar 0))
    (baseFull (.check_const _ _ _ _ _ _ rfl typedNil substNil ⟨rfl,rfl⟩)) checkProp rfl (by decide) ⟨rfl,rfl⟩

theorem checkCons : Core.Check before.1 before.2 consE listType := by
  have c : Core.Check before.1 before.2 C consInst :=
    baseFull (.check_const _ _ _ _ _ _ rfl typedCons substCons ⟨rfl,rfl⟩)
  have a := appCheck (Γ := before) (B := .pi (.bvar 0) (.pi (listOf (.bvar 1)) (listOf (.bvar 2))))
    c checkProp rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := before) (A := prop) (B := .pi listType listType) a checkPoint rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := before) (A := listType) (B := listType) b checkNil rfl (by decide) ⟨rfl,rfl⟩

theorem checkMotive : Core.Check before.1 before.2 motive (.pi listType (.sort two)) :=
  lamCheck (d := 0) (b := .sort one) (T := .sort two) checkListType checkSortOne (by decide) ⟨rfl,rfl⟩
    trivial (by decide)

theorem motiveRed {x : Expr} (lc : x.lbr = 0) :
    Core.Red before.1 before.2 (.app motive x) (.sort one) :=
  Recursive.beta lc (b := .sort one) (by decide) ⟨lc,rfl⟩

theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq before.1 before.2 (.sort one) (.app motive x) true := by
  have forward : Core.DefEq before.1 before.2 (.app motive x) (.sort one) true :=
    baseFull (.defeq_red _ _ _ true true false (motiveRed lc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨lc,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,lc,.inr rfl⟩)

def minorType := Expr.pi prop (.pi listType (.pi (.sort one) (.sort one)))
def minorExpected := Expr.pi prop (.pi listType (.pi (.app motive (.bvar 0))
  (.app motive (apps C [prop,.bvar 2,.bvar 1]))))

theorem checkMinor : Core.Check before.1 before.2 minor minorType := by
  have mid : Core.Check before.1 before.2 (.lam listType (.lam (.sort one) (.bvar 0)))
      (.pi listType (.pi (.sort one) (.sort one))) := by
    have i2 : Core.Check before.1 before.2 (.lam (.sort one) (.bvar 0)) (.pi (.sort one) (.sort one)) :=
      lamCheck (d := 2) (b := .bvar 0) (T := .sort one) checkSortOne
        (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
    exact lamCheck (d := 1) (b := .lam (.sort one) (.bvar 0)) (T := .pi (.sort one) (.sort one))
      checkListType i2 (by decide) ⟨rfl,rfl⟩ (by simp [agrees]) (by decide)
  exact lamCheck (d := 0) (b := .lam listType (.lam (.sort one) (.bvar 0)))
    (T := .pi listType (.pi (.sort one) (.sort one))) checkProp mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,listType,listOf,prop]) (by decide)

theorem minorConversion : Core.DefEq before.1 before.2 minorType minorExpected true := by
  let h := Expr.fvar 0 prop
  let t := Expr.fvar 1 listType
  have inner : Core.DefEq before.1 before.2 (.pi (.sort one) (.sort one))
      (.pi (.app motive t) (.app motive (apps C [prop,h,t]))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 2 true true (fun _ => toMotive rfl) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (.inst_skip _ _ _ rfl (by decide))
      (fun _ => toMotive rfl) ⟨rfl,rfl,.inr rfl⟩)
  have mid : Core.DefEq before.1 before.2 (.pi listType (.pi (.sort one) (.sort one)))
      (.pi listType (.pi (.app motive (.bvar 0)) (.app motive (apps C [prop,h,.bvar 1])))) true :=
    baseFull (.defeq_pi _ _ _ _ _ _ 1 true true (fun h => (h rfl).elim) (by decide) (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
      (fun _ => inner) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => mid) ⟨rfl,rfl,.inr rfl⟩)

theorem checkComputed : Core.Check before.1 before.2 computed (.app motive consE) := by
  have start : Core.Check before.1 before.2 recursor recInst :=
    baseFull (.check_const _ _ _ _ _ _ rfl typedRec substRec ⟨rfl,rfl⟩)
  have f := appCheck (Γ := before) (B := .pi motiveInst (.pi nilMinorInst (.pi consMinorInst
    (.pi (listOf (.bvar 3)) (.app (.bvar 3) (.bvar 0)))))) start checkProp rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := before) (A := .pi listType (.sort two))
    (B := .pi (.app (.bvar 0) nilE) (.pi (.pi prop (.pi listType (.pi (.app (.bvar 3) (.bvar 0))
      (.app (.bvar 4) (apps C [prop,.bvar 2,.bvar 1])))))
      (.pi listType (.app (.bvar 3) (.bvar 0))))) f checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have n : Core.Check before.1 before.2 (apps recursor [prop,motive,prop])
      (.pi minorExpected (.pi listType (.app motive (.bvar 0)))) :=
    baseFull (.check_app _ _ _ _ _ _ _ g (.inl rfl) checkProp (fun _ => toMotive rfl)
      (plugCorrect _ rfl _ _ (by decide)) ⟨rfl,rfl⟩)
  have m : Core.Check before.1 before.2 (apps recursor arguments)
      (.pi listType (.app motive (.bvar 0))) :=
    baseFull (.check_app _ _ _ _ _ _ _ n (.inl rfl) checkMinor (fun _ => minorConversion)
      (plugCorrect _ rfl _ _ (by decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := before) (A := listType) (B := .app motive (.bvar 0)) m checkCons rfl (by decide) ⟨rfl,rfl⟩

theorem computedSort : HasSort before computed one := ⟨_,checkComputed,.inr (motiveRed rfl)⟩

/-! Iota for the two List equations, in any context keeping the family facts. -/

def consRow : RecursorRows.Row :=
  ⟨3,2,0,1,[two,.zero],[.zero],arguments,[],[],consE,consE,[prop],[point,nilE],consBody,consRhsInst⟩
def nilRow : RecursorRows.Row :=
  ⟨3,1,0,0,[two,.zero],[.zero],arguments,[],[],nilE,nilE,[prop],[],nilBody,nilRhsInst⟩

/-- Iota at row `w` for constructor `c` at position `pos` in the member,
whose recursor spine is `sp` and constructor spine is `cs`. -/
local macro "listIota" w:term:max c:term:max j:term:max pos:term:max sp:term:max cs:term:max : tactic => `(tactic| (
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ $w
  · exact ⟨rfl,rfl,$sp,.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact $cs
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,$c,rfl,rfl,rfl,rfl,rfl⟩,by listLevels,rfl⟩
  · left
    refine ⟨0,$j,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,.succ (.param 0),
      .inr ⟨member,.head _,$c,rfl,rfl,rfl⟩,
      .inr ⟨member,.head _,$c,$pos,rfl,rfl,rfl⟩,
      ?_,?_,?_,?_,.lp_succ _⟩
    · first | exact typedRec | exact .inl typedRec
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · first | exact .inl typedFormer | exact typedFormer
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩))

theorem consFires : Core.Red before.1 before.2 computed
    (apps consRhsInst (arguments ++ [point,nilE])) := by
  listIota consRow (consCtorAt root) 1 (.tail _ (.head _))
    (spine 3 [two,.zero] [prop,motive,prop,minor,consE]) (spine 2 [.zero] [prop,point,nilE])

theorem nilFires : Core.Red before.1 before.2 recursiveCall (apps nilRhsInst arguments) := by
  listIota nilRow (nilCtorAt root) 0 (.head _)
    (spine 3 [two,.zero] [prop,motive,prop,minor,nilE]) (spine 1 [.zero] [prop])

theorem consReduces : Core.Red before.1 before.2 computed recursiveCall :=
  baseFull (.red_trans _ _ _ consFires (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem nilReduces : Core.Red before.1 before.2 recursiveCall prop :=
  baseFull (.red_trans _ _ _ nilFires (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)

/-! Admission of the definition. -/

theorem bodyConversion : Converts before prop computed := by
  have reduced : Core.Red before.1 before.2 computed prop :=
    baseFull (.red_trans _ _ _ consReduces nilReduces ⟨rfl,rfl⟩)
  have back : Core.DefEq before.1 before.2 computed prop false :=
    baseFull (.defeq_red _ _ _ false false false reduced (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl,.inl rfl⟩)
  exact .inr (baseFull (.defeq_symm _ _ false false back ⟨rfl,rfl,.inl rfl⟩))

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
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkPoint,bodyConversion⟩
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

theorem consFiresAfter : Core.Red after.1 after.2 computed
    (apps consRhsInst (arguments ++ [point,nilE])) := by
  listIota consRow (consCtorAt root) 1 (.tail _ (.head _))
    (spine 3 [two,.zero] [prop,motive,prop,minor,consE]) (spine 2 [.zero] [prop,point,nilE])

theorem nilFiresAfter : Core.Red after.1 after.2 recursiveCall (apps nilRhsInst arguments) := by
  listIota nilRow (nilCtorAt root) 0 (.head _)
    (spine 3 [two,.zero] [prop,motive,prop,minor,nilE]) (spine 1 [.zero] [prop])

theorem consReducesAfter : Core.Red after.1 after.2 computed recursiveCall :=
  baseFull (.red_trans _ _ _ consFiresAfter (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)

theorem nilReducesAfter : Core.Red after.1 after.2 recursiveCall prop :=
  baseFull (.red_trans _ _ _ nilFiresAfter (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)

end VLean.TermAdmission.UserListElimination

namespace VLean.TermAdmission.UserListElimination
open Core Core.Admission
open Core.Families.Example.ListFamily (nilCtorAt consCtorAt)

/-- A recursive list computation supplies a definition's declared type. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let listType : Expr := .app (.const 0 [.zero]) prop
    let nil : Expr := .app (.const 1 [.zero]) prop
    let cons : Expr := Families.apps (.const 2 [.zero]) [prop,point,nil]
    let motive : Expr := .lam listType (.sort one)
    let minor : Expr := .lam prop (.lam listType (.lam (.sort one) (.bvar 0)))
    let arguments : List Expr := [prop,motive,prop,minor]
    let recursor : Expr := .const 3 [.succ one,.zero]
    let computed : Expr := Families.apps recursor (arguments ++ [cons])
    let recursiveCall : Expr := Families.apps recursor (arguments ++ [nil])
    let declaration : Point := ⟨4,.str .anonymous "listFoldType",0,computed,.definition point⟩
    let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
    let parameter : Expr := .sort (.succ (.param 0))
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nilCtor consCtor : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧ b.members = [m] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.former.index = 0 ∧ m.recursor.index = 3 ∧
      m.former.type = .pi parameter parameter ∧
      m.ctors = [nilCtor,consCtor] ∧ nilCtor.index = 1 ∧ consCtor.index = 2 ∧
      nilCtor.type = .pi parameter (listAt 0) ∧
      consCtor.type = .pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2))) ∧
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed recursiveCall ∧ Core.Red Γ.1 Γ.2 recursiveCall prop := by
  intro one prop point listType nil cons motive minor arguments recursor computed recursiveCall
    declaration listAt parameter
  refine ⟨after,⟨_,reaches⟩,block,member,nilCtorAt root,consCtorAt root,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,unprotected,?_,trivial,consReducesAfter,nilReducesAfter⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inl unprotected

end VLean.TermAdmission.UserListElimination
