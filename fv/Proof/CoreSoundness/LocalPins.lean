import Proof.CoreSoundness.LocalFull
import Lean.Elab.Tactic

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (Fact BaseRowSchema Derivation)
variable {s : Environment} {ds : RecursorRows.Declarations} {K A : Nat → Prop} {P : Fact → Prop}
variable {allow : Nat → Bool}

theorem pinTest {c n : Nat} :
    ImplicitPin (pinSource s allow) c n ↔ allow c = true ∧ ImplicitPin s c n := by
  cases h : allow c <;> simp [ImplicitPin,pinSource,h]

private theorem explicitKept {f : Fact} {c : Nat} (h : explicitPin f = some c) (k : Subjects K f) : K c := by
  unfold explicitPin at h
  split at h
  · cases h; exact k.1
  · cases h; exact k.2.1
  · cases h

private theorem localConditions {f : Fact} (k : Subjects K f)
    (cl : Closed (pinSource s allow) ds K) : Closed (rowSource s allow f) ds K := by
  refine ⟨⟨cl.type,cl.value,?_⟩,cl.family,cl.rhs⟩
  intro c n t p pin typed
  obtain ⟨enabled,seen⟩ := pinTest.mp pin
  rcases Bool.or_eq_true_iff.mp enabled with yes | yes
  · exact cl.pinned _ _ _ _ (pinTest.mpr ⟨yes,seen⟩) typed
  · exact explicitKept (by simpa using yes) k

private theorem natAddr {c : Nat} (h : (pinSource s allow).natAddress c = true) : s.natAddress c = true :=
  (Bool.and_eq_true_iff.mp h).2
private theorem natCtor {c : Nat} {b : Bool} (h : (pinSource s allow).natCtorAddress c = some b) :
    s.natCtorAddress c = some b := by cases he : allow c <;> simp_all [pinSource]
private theorem boolCtor {c : Nat} {b : Bool} (h : (pinSource s allow).boolCtorAddress c = some b) :
    s.boolCtorAddress c = some b := by cases he : allow c <;> simp_all [pinSource]
private theorem strPin {c : Nat} {pin : StringPin} (h : (pinSource s allow).stringAddress c = some pin) :
    s.stringAddress c = some pin := by cases he : allow c <;> simp_all [pinSource]
private theorem strConst {c n p : Nat} {pin : StringPin} (h : stringConstant (pinSource s allow) c pin n p) :
    stringConstant s c pin n p := ⟨strPin h.1,h.2⟩
private theorem charList {str : String} {i : Nat} {e : Expr} (h : StringList (pinSource s allow) str i e) :
    StringList s str i e := by
  induction h with
  | string_list_nil => apply StringList.string_list_nil <;> first | assumption | (apply strConst; assumption)
  | string_list_cons => apply StringList.string_list_cons <;> first | assumption | (apply strConst; assumption)
private theorem packAt {b : Bool} (h : NatCtorSlot (pinSource s allow) b) : NatCtorSlot s b := by
  obtain ⟨c,p,t,addr,ty⟩ := h
  exact ⟨c,p,t,natCtor addr,ty⟩
private theorem strAt {pin : StringPin} {n : Nat} (h : StringSlot (pinSource s allow) pin n) : StringSlot s pin n := by
  obtain ⟨c,p,head⟩ := h
  exact ⟨c,p,strConst head⟩
private theorem supportAt (b : Bool) :
    ((basePolicy b).packing (pinSource s allow) → (basePolicy b).packing s) ∧
    ((basePolicy b).natural (pinSource s allow) → (basePolicy b).natural s) ∧
    ((basePolicy b).string (pinSource s allow) → (basePolicy b).string s) := by
  cases b
  · exact ⟨id,id,id⟩
  · have nat (h : NatSlots (pinSource s allow)) : NatSlots s := ⟨packAt h.1,packAt h.2⟩
    exact ⟨packAt,nat,fun ⟨n,o,l,c,f⟩ => ⟨nat n,strAt o,strAt l,strAt c,strAt f⟩⟩
private theorem shapeAt {e : Expr} (h : Shape (pinSource s allow) e) : Shape s e := by
  cases h with
  | shape_const => apply Shape.shape_const <;> assumption
  | shape_other => apply Shape.shape_other <;> assumption

-- Copy every data operand, leaving only proofs that mention a changed address
-- observation. No new proof column is accepted without a kernel-checked term.
open Lean Elab Tactic Meta in
local elab "unmaskRow" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← whnf (← goal.getType)
  let .const rel _ := t.getAppFn | throwError "expected a row"
  let name := (← getMainTag).getString!
  let ctorName := rel.str name
  let ctor ← getConstInfoCtor ctorName
  let mut term := mkAppN (mkConst ctorName) (t.getAppArgs.extract 0 ctor.numParams)
  let fields := (← getLCtx).getFVarIds
  let start := fields.size - ctor.numFields
  let mut goals := #[]
  for j in [:ctor.numFields] do
    let .forallE _ domain _ _ ← whnf (← inferType term) | throwError "expected a row operand"
    let original := mkFVar fields[start+j]!
    if ← isDefEq (← inferType original) domain then term := mkApp term original
    else
      let g ← mkFreshExprSyntheticOpaqueMVar domain
      goals := goals.push g.mvarId!
      term := mkApp term g
  goal.assign term
  replaceMainGoal goals.toList

private theorem base {f : Fact} (checked : Bool) (row : BaseRowSchema (pinSource s allow) (basePolicy checked) P f) :
    BaseRowSchema s (basePolicy checked) P f := by
  obtain ⟨pack,nat,str⟩ := supportAt (s := s) (allow := allow) checked
  cases row <;> unmaskRow <;> first
    | (apply natAddr; assumption) | (apply natCtor; assumption) | (apply boolCtor; assumption)
    | (apply strPin; assumption) | (apply strConst; assumption) | (apply charList; assumption)
    | (apply pack; assumption) | (apply nat; assumption) | (apply str; assumption)
    | (apply shapeAt; assumption) | (intro h; apply shapeAt; solve_by_elim)

open Lean Elab Tactic Meta in
local elab "reuseRow" : tactic => withMainContext do
  let target ← whnf (← getMainTarget)
  let .const relation _ := target.getAppFn | throwError "expected a row"
  let ctor := mkIdent (relation.str (← getMainTag).getString!)
  evalTactic (← `(tactic| apply $ctor:ident <;> assumption))

private theorem ordinaryRow (checked : Bool) {f : Fact} (row : Rule checked (pinSource s allow) ds P f) :
    Rule checked s ds P f := by
  cases row with
  | core r =>
    apply Core.Recursive.FullRowWith.core
    cases r with
    | base br =>
      apply Core.Recursive.RowWith.base
      cases checked
      · exact base false br
      · exact base true br
    | @structureEq kind a b m h =>
      apply Core.Recursive.RowWith.structureEq (kind := kind)
      cases checked <;> cases h <;> reuseRow
    | reduce h => cases checked <;> exact .reduce h
    | check_proj _ _ _ _ r cl => cases checked <;> exact .check_proj _ _ _ _ r cl
    | infer_proj _ _ _ _ r cl => cases checked <;> exact .infer_proj _ _ _ _ r cl
  | lift h =>
    apply Core.Recursive.FullRowWith.lift
    cases checked <;> cases h <;> apply QuotientRows.ReductionWith.red_quot_lift <;> assumption
  | ind h =>
    apply Core.Recursive.FullRowWith.ind
    cases h <;> apply QuotientRows.ReductionWith.red_quot_ind <;> assumption
  | @iota kind e out h =>
    apply Core.Recursive.FullRowWith.iota (k := kind)
    cases checked <;> cases h <;> reuseRow
  | guard h =>
    obtain ⟨kind,h⟩ := h
    apply Core.Recursive.FullRowWith.guard
    refine ⟨kind,?_⟩
    cases h <;> reuseRow

theorem replayPins (cl : Closed (pinSource s allow) ds K)
    (sub : ∀ i, K i → A i) {f : Fact} (tree : PinTree s ds allow f) :
    Subjects K f → Output K f ∧ PinTree (source s A) (tables ds A) allow f ∧
      Recursive.Full (source s A) (tables ds A) f := by
  induction tree with
  | step inputs row _ ih =>
    intro k
    obtain ⟨ko,r⟩ := fullStep true (localConditions k cl) sub (fun i h ki => (ih i h ki).1) k (Recursive.schemaFullRow row)
    exact ⟨ko,.step (Filter K inputs) (Recursive.concreteFullRow r) (fun i ⟨h,ki⟩ => (ih i h ki).2.1),
      .step (Filter K inputs) (Recursive.concreteFullRow (ordinaryRow true r)) (fun i ⟨h,ki⟩ => (ih i h ki).2.2)⟩

end VLean.CoreSoundness.Locality
