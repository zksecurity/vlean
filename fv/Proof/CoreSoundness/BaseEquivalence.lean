import Proof.CoreSoundness.ErasedRows
import Lean.Elab.Tactic
import Proof.CoreSoundness.RecursiveEmbedding
import Proof.CoreSoundness.RecursiveProjection
import Spec.CoreSoundness.Claims

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation BaseConditions transcribedBase)

-- Both judgments share reduction and guards, and differ on the two binder comparisons.
def legacy (strengthened : Bool) (s : Environment) : Fact → Prop
  | .red a b => if strengthened then VLean.CoreSoundness.Red s a b else Core.BaseView.Red s a b
  | .stuck a b => if strengthened then VLean.CoreSoundness.Stuck s a b else Core.BaseView.Stuck s a b
  | .normal a b => if strengthened then VLean.CoreSoundness.Normal s a b else Core.BaseView.Normal s a b
  | .natSafe a b => if strengthened then VLean.CoreSoundness.NatSafe s a b else Core.BaseView.NatSafe s a b
  | .check a t => if strengthened then VLean.CoreSoundness.Check s a t else Core.BaseView.Check s a t
  | .infer a t => if strengthened then VLean.CoreSoundness.Infer s a t else Core.BaseView.Infer s a t
  | .defeq a b mode => if strengthened then VLean.CoreSoundness.DefEq s a b mode else Core.BaseView.DefEq s a b mode
  | .expansion str e => if strengthened then VLean.CoreSoundness.StringExpansion s str e else Core.BaseView.StringExpansion s str e

private def conditions : Bool → BaseConditions
  | true => basePremises
  | false => transcribedBase

private theorem carryOptional {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {a b : Expr}
    (h : a = b ∨ P (.red a b)) : a = b ∨ Q (.red a b) := h.imp_right (lift _)
private theorem carryReads {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {f : Primitive.ReadFlags} {a l w : Expr}
    (h : f.steps (Core.Recursive.Red P) a l w) : f.steps (Core.Recursive.Red Q) a l w :=
  fun i b => lift _ (h i b)
private theorem carrySafety {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {a b : Expr} {need : Prop}
    (h : safePremise (Core.Recursive.NatSafe P) a b need) : safePremise (Core.Recursive.NatSafe Q) a b need :=
  h.imp_left (lift _)
private theorem carrySides {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {env : ConstEnv} {a b x y : Expr} {mode : Bool}
    (h : congruenceSides env (Core.Recursive.NatSafe P) (Core.Recursive.Normal P) a b x y mode) :
    congruenceSides env (Core.Recursive.NatSafe Q) (Core.Recursive.Normal Q) a b x y mode :=
  ⟨carrySafety lift h.1,carrySafety lift h.2.1,fun k => lift _ (h.2.2.1 k),fun k => lift _ (h.2.2.2 k)⟩
private theorem carryLam {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {b : Bool} {x y : Expr} {mode : Bool}
    (h : (conditions b).lam P x y mode) : (conditions b).lam Q x y mode := by
  cases b
  · trivial
  · obtain ⟨u,v,m,l,r,t⟩ := h
    exact ⟨u,v,m,fun k => lift _ (l k),fun k => lift _ (r k),fun k j => lift _ (t k j)⟩
private theorem carryEta {P Q : Fact → Prop} (lift : ∀ i, P i → Q i) {b : Bool} {x y a : Expr} {d : Nat} {mode : Bool}
    (h : (conditions b).eta P x y a d mode) : (conditions b).eta Q x y a d mode := by
  cases b
  · trivial
  · obtain ⟨u,v,m,t,op,eq⟩ := h
    exact ⟨u,v,m,lift _ t,op,fun k => lift _ (eq k)⟩

-- Use the identically named constructor of the judgment at the goal.
open Lean Elab Tactic Meta in
local elab "matchingRow" : tactic => withMainContext do
  let tag ← getMainTag
  let target ← whnf (← getMainTarget)
  let .const relation _ := target.getAppFn | throwError "expected a row judgment, got {target}"
  let ctor := mkIdent (relation.str tag.getString!)
  evalTactic (← `(tactic| apply $ctor:ident))

private theorem carryBase {s : Environment} {b : Bool} {P Q : Fact → Prop} {f : Fact}
    (lift : ∀ i, P i → Q i) (row : BaseRowSchema s (conditions b) P f) : BaseRowSchema s (conditions b) Q f := by
  cases row <;> matchingRow <;> first
    | assumption | (apply carryOptional lift; assumption) | (apply carryReads lift; assumption)
    | (apply carrySafety lift; assumption) | (apply carrySides lift; assumption)
    | (apply carryLam lift; assumption) | (apply carryEta lift; assumption)
    | (apply lift; assumption) | (intros; apply lift; solve_by_elim)

private theorem interpreted {s : Environment} {b : Bool} {f : Fact}
    (row : BaseRowSchema s (conditions b) (legacy b s) f) : legacy b s f := by
  cases b <;> cases row
  all_goals first
    | (matchingRow <;> first | assumption | trivial)
    | (rename_i bind _; obtain ⟨u,v,m,l,r,eq⟩ := bind; matchingRow <;> assumption)
    | (rename_i bind _ _; obtain ⟨u,v,m,l,op,eq⟩ := bind; matchingRow <;> assumption)

private theorem baseToLegacy {b : Bool} {s : Environment} {f : Fact} (h : Derivation (BaseRowSchema s (conditions b)) f) :
    legacy b s f := by
  induction h with
  | step _ row _ ih => exact interpreted (carryBase ih row)

theorem embedLegacy {s : Environment} {facts : Fact → Prop}
    (base : ∀ {f}, BaseRow s facts f → facts f) {f : Fact} (h : legacy true s f) : facts f := by
  cases f <;> first | exact embedRed @base h | exact embedCheck @base h | exact embedInfer @base h
                    | exact embedDefEq @base h | exact embedNatSafe @base h | exact embedNormal @base h
                    | exact embedStuck @base h | exact embedStringExpansion @base h

private theorem toSchema {s : Environment} {inputs : Fact → Prop} {f : Fact}
    (row : BaseRow s inputs f) : BaseRowSchema s basePremises inputs f := by
  cases row <;> matchingRow <;> assumption

private theorem toSchemaTree {s : Environment} {f : Fact} (proof : Base s f) :
    Derivation (BaseRowSchema s basePremises) f := by
  induction proof with
  | step inputs row premises ih => exact .step inputs (toSchema row) ih

theorem strengthenedBase_iff {s : Environment} {f : Fact} :
    Derivation (BaseRow s) f ↔ legacy true s f :=
  ⟨fun h => baseToLegacy (b := true) (toSchemaTree h),embedLegacy (fun row => .step _ row (fun _ x => x))⟩

private abbrev Raw (s : Environment) := Derivation (BaseRowSchema s transcribedBase)

private theorem rawBase {s : Environment} {f : Fact} (r : BaseRowSchema s transcribedBase (Raw s) f) : Raw s f :=
  .step _ r (fun _ x => x)

private theorem rawOptional {s : Environment} {a b : Expr} (h : a = b ∨ Core.BaseView.Red s a b) :
    a = b ∨ Raw s (.red a b) := h.imp_right (embedRedSchema (@rawBase s))
private theorem rawSafety {s : Environment} {a b : Expr} {need : Prop} (h : safePremise (Core.BaseView.NatSafe s) a b need) :
    safePremise (Core.Recursive.NatSafe (Raw s)) a b need := h.imp_left (embedNatSafeSchema (@rawBase s))
private theorem rawSides {s : Environment} {a b x y : Expr} {mode : Bool}
    (h : congruenceSides s.observations (Core.BaseView.NatSafe s) (Core.BaseView.Normal s) a b x y mode) :
    congruenceSides s.observations (Core.Recursive.NatSafe (Raw s)) (Core.Recursive.Normal (Raw s)) a b x y mode :=
  ⟨rawSafety h.1,rawSafety h.2.1,fun k => embedNormalSchema (@rawBase s) (h.2.2.1 k),
    fun k => embedNormalSchema (@rawBase s) (h.2.2.2 k)⟩

local macro "rawPremise" : tactic => `(tactic| first
  | assumption | trivial | (apply rawOptional; assumption) | (apply rawSafety; assumption)
  | (apply rawSides; assumption) | (apply embedRedSchema (@rawBase _); assumption)
  | (apply embedNormalSchema (@rawBase _); assumption) | (apply embedNatSafeSchema (@rawBase _); assumption)
  | (intros; apply embedNormalSchema (@rawBase _); solve_by_elim))

-- A branch of the old mutual recursor is named for the same Rust row as BaseRow.
open Lean Elab Tactic in
local elab "rawBranch" : tactic => do
  let ctor := mkIdent (``BaseRowSchema |>.str (← getMainTag).getString!)
  evalTactic (← `(tactic| (intros; apply rawBase; apply $ctor:ident <;> rawPremise)))

theorem transcribedBase_iff {s : Environment} {f : Fact} :
    Derivation (BaseRowSchema s transcribedBase) f ↔ legacy false s f := by
  refine ⟨baseToLegacy (b := false),?_⟩
  intro h
  cases f
  case red => exact embedRedSchema (@rawBase s) h
  case stuck => exact embedStuckSchema (@rawBase s) h
  case normal => exact embedNormalSchema (@rawBase s) h
  case natSafe => exact embedNatSafeSchema (@rawBase s) h
  case check =>
    apply Core.BaseView.Check.rec (motive_1 := fun e t _ => Raw s (.check e t))
      (motive_2 := fun e t _ => Raw s (.infer e t)) (motive_3 := fun e t m _ => Raw s (.defeq e t m))
      (motive_4 := fun str t _ => Raw s (.expansion str t)) (t := h) <;> rawBranch
  case infer =>
    apply Core.BaseView.Infer.rec (motive_1 := fun e t _ => Raw s (.check e t))
      (motive_2 := fun e t _ => Raw s (.infer e t)) (motive_3 := fun e t m _ => Raw s (.defeq e t m))
      (motive_4 := fun str t _ => Raw s (.expansion str t)) (t := h) <;> rawBranch
  case defeq =>
    apply Core.BaseView.DefEq.rec (motive_1 := fun e t _ => Raw s (.check e t))
      (motive_2 := fun e t _ => Raw s (.infer e t)) (motive_3 := fun e t m _ => Raw s (.defeq e t m))
      (motive_4 := fun str t _ => Raw s (.expansion str t)) (t := h) <;> rawBranch
  case expansion =>
    apply Core.BaseView.StringExpansion.rec (motive_1 := fun e t _ => Raw s (.check e t))
      (motive_2 := fun e t _ => Raw s (.infer e t)) (motive_3 := fun e t m _ => Raw s (.defeq e t m))
      (motive_4 := fun str t _ => Raw s (.expansion str t)) (t := h) <;> rawBranch

theorem ofProjectionStructure {s : Environment} {ds : RecursorRows.Declarations} {f : Fact}
    (h : CoreTree s ds.toDeclarations f) : Full s ds f := by
  induction h with
  | step inputs row _ ih => exact .step inputs (.core row) ih

theorem baseRed (s : Environment) : Core.Recursive.Red (Base s) = VLean.CoreSoundness.Red s := by
  funext a b; exact propext (strengthenedBase_iff (f := .red a b))

theorem baseCheck (s : Environment) : Core.Recursive.Check (Base s) = VLean.CoreSoundness.Check s := by
  funext a b; exact propext (strengthenedBase_iff (f := .check a b))

theorem baseInfer (s : Environment) : Core.Recursive.Infer (Base s) = VLean.CoreSoundness.Infer s := by
  funext a b; exact propext (strengthenedBase_iff (f := .infer a b))

theorem baseDefEq (s : Environment) : Core.Recursive.DefEq (Base s) = VLean.CoreSoundness.DefEq s := by
  funext a b i; exact propext (strengthenedBase_iff (f := .defeq a b i))

theorem baseStuck (s : Environment) : Core.Recursive.Stuck (Base s) = VLean.CoreSoundness.Stuck s := by
  funext a b; exact propext (strengthenedBase_iff (f := .stuck a b))

theorem baseNormal (s : Environment) : Core.Recursive.Normal (Base s) = VLean.CoreSoundness.Normal s := by
  funext a b; exact propext (strengthenedBase_iff (f := .normal a b))

theorem baseNatSafe (s : Environment) : Core.Recursive.NatSafe (Base s) = VLean.CoreSoundness.NatSafe s := by
  funext a b; exact propext (strengthenedBase_iff (f := .natSafe a b))

theorem baseStringExpansion (s : Environment) : Core.Recursive.StringExpansion (Base s) = VLean.CoreSoundness.StringExpansion s := by
  funext a b; exact propext (strengthenedBase_iff (f := .expansion a b))

theorem rawFullOfLegacy {s : Environment} {ds : RecursorRows.Declarations} {f : Fact}
    (h : legacy false s f) : Core.Erased.Full s ds f := by
  have b := transcribedBase_iff.mpr h
  clear h
  induction b with
  | step inputs row premises ih => exact .step inputs (.core (.base row)) ih

end VLean.Core.Recursive
