import Proof.K.History.Locality.Declarations
import Lean.Elab.Tactic

/- Base rows over an agreeing target. Premises and expression operands stay fixed. -/
set_option autoImplicit false
namespace VLean.K.History.Locality
open VLean.Core VLean.Core.Primitive
open VLean.Core.Recursive (Fact BaseRow)
open VLean.CoreSoundness.Locality

variable {s t : Environment} {ds dt : RecursorRows.Declarations} {K : Nat → Prop} {P : Fact → Prop}

-- Reuse each proof column whose type is unchanged and leave the environment
-- observations as goals.
open Lean Elab Tactic Meta in
local elab "carryRow" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← goal.getType
  let ctorName := ``BaseRow |>.str (← getMainTag).getString!
  let ctor ← getConstInfoCtor ctorName
  let mut term := mkAppN (mkConst ctorName) (type.getAppArgs.extract 0 ctor.numParams)
  let fields := (← getLCtx).getFVarIds
  let start := fields.size - 1 - ctor.numFields -- the retained subject is last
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

theorem Agreement.base (ag : Agreement s ds t dt K) (kept : Retained K P) {f : Fact} (k : Subjects K f)
    (row : BaseRow (source s K) P f) : BaseRow t P f := by
  cases row
  case normal_proj x xHead c i args xArgs head inner target allowed =>
    have kx : Kept K x := (spineKept head k).1
    exact .normal_proj _ _ _ _ _ _ _ head inner target (ag.cheapProjHead (spineKept target kx).1 allowed)
  all_goals carryRow
  all_goals first
    | exact ag.shape k (by assumption)
    | exact ag.shape k.1 (by assumption)
    | exact ag.shape k.2 (by assumption)
    | exact fun ended => ag.shape k.2 (by solve_by_elim)
    | exact ag.stringConstant (by assumption)
    | exact ag.stringList (by assumption)
    | exact ag.stringSlots (by assumption)
    | exact ag.natSlots (by assumption)
    | exact ag.natCtorSlot (by assumption)
    | exact ag.sides k.1 k.2 (by assumption)
    | exact ag.notEager k.2 (by assumption)
    | exact ag.deltaFreeHead (spineKept (by assumption) k.2).1 (by assumption)
    | (rw [ag.isDefOrThm k.1]; assumption)
    | (rw [ag.primitiveClass (kept.optional (by assumption) k.2)]; assumption)
    | skip
  -- The remaining slots carry a sliced publication or head a retained subject.
  all_goals
    have spine {e head : Expr} {args : List Expr} (sp : Spine e head args) (ke : Kept K e) :
      Kept K head := (spineKept sp ke).1
    simp only [source,Subjects,Kept] at *
    grind only [= Kept, Agreement]

end VLean.K.History.Locality
