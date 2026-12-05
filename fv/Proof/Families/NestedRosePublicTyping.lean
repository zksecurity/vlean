import Spec.FamilySoundness.NestedRoseDraft
import Proof.TermAdmission.UserListElimination
import Proof.Families.ExampleLevels

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested CoreSoundness
open Core.Families.Example
open Core.Recursive (baseFull)

abbrev before := VLean.TermAdmission.UserListElimination.before
abbrev noRoles : Roles := fun _ _ => none
abbrev mid := block.staged before noRoles
abbrev v : Level := .param 0
abbrev nilType : Expr := .pi (.sort one) (.app (.const 0 [.zero]) (.bvar 0))
abbrev consType : Expr := .pi (.sort one) (.pi (.bvar 0)
  (.pi (.app (.const 0 [.zero]) (.bvar 1)) (.app (.const 0 [.zero]) (.bvar 2))))

theorem listTyped : Check mid.1 mid.2 (.const 0 [.zero]) (.pi (.sort one) (.sort one)) :=
  baseFull (.check_const 0 1 0 _ _ _ rfl (.inl (.inl VLean.TermAdmission.UserListElimination.typedFormer))
    VLean.TermAdmission.UserListElimination.substFormer ⟨rfl,rfl⟩)

theorem nilTyped : Check mid.1 mid.2 (.const 1 [.zero]) nilType :=
  baseFull (.check_const 1 1 0 _ _ _ rfl (.inl (.inl VLean.TermAdmission.UserListElimination.typedNil))
    VLean.TermAdmission.UserListElimination.substNil ⟨rfl,rfl⟩)

theorem consTyped : Check mid.1 mid.2 (.const 2 [.zero]) consType :=
  baseFull (.check_const 2 1 0 _ _ _ rfl (.inl (.inl VLean.TermAdmission.UserListElimination.typedCons))
    VLean.TermAdmission.UserListElimination.substCons ⟨rfl,rfl⟩)

theorem roseTyped : Check mid.1 mid.2 rose (.sort one) :=
  baseFull (.check_const 4 0 0 _ _ _ rfl (.inl (.inr ⟨_,.head _,rfl,rfl,rfl⟩))
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem nodeTyped : Check mid.1 mid.2 nodeHead (.pi children rose) :=
  baseFull (.check_const 5 0 0 _ _ _ rfl (.inl (.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩))
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

local macro "keepLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstls_skip _ _ rfl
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

theorem recTyped : Check mid.1 mid.2 (.const 6 [v]) recType := by
  refine baseFull (.check_const 6 1 0 [v] recType recType rfl
     (.inl (.inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩)) ?_ ⟨rfl,rfl⟩)
  keepLevels

theorem auxTyped : Check mid.1 mid.2 (.const 7 [v]) auxType := by
  refine baseFull (.check_const 7 1 0 [v] auxType auxType rfl
     (.inr ⟨rfl,_,.head _,rfl,rfl,rfl⟩) ?_ ⟨rfl,rfl⟩)
  keepLevels

theorem checkAppExact {f x A B : Expr}
    (fn : Check mid.1 mid.2 f (.pi A B)) (arg : Check mid.1 mid.2 x A)
    (bounds : x.lbr = 0 ∧ B.lbr ≤ 1) (closed : closedPair (.app f x) (plug [x] 0 B)) :
    Check mid.1 mid.2 (.app f x) (plug [x] 0 B) :=
  appCheck (Γ := mid) fn arg bounds.1 bounds.2 closed

theorem checkPiExact {a b : Expr} {u w u' : Level}
    (dom : Check mid.1 mid.2 a (.sort u))
    (body : Check mid.1 mid.2 (plug [.fvar (Expr.pi a b).fvb a] 0 b) (.sort w))
    (imax : LIMaxS u w u') (cl : (Expr.pi a b).lbr = 0) : Check mid.1 mid.2 (.pi a b) (.sort u') :=
  piCheck (Γ := mid) dom body imax cl

local syntax "roseCheck" : tactic
open Lean Elab Tactic in
local elab_rules : tactic | `(tactic| roseCheck) => withMainContext do
  let goal ← getMainGoal
  let otherGoals := (← getGoals).tail
  let target ← goal.getType
  let args := target.getAppArgs
  let i := args.size - 1
  let w ← Meta.mkFreshExprMVar (some (← Meta.inferType args[i]!))
  let m ← Meta.mkFreshExprSyntheticOpaqueMVar (mkAppN target.getAppFn (args.set! i w))
  setGoals [m.mvarId!]
  evalTactic (← `(tactic|
 first | exact roseTyped | exact listTyped | exact nilTyped | exact consTyped | exact nodeTyped | exact recTyped | exact auxTyped
       | exact baseFull (.check_sort _ ⟨rfl,rfl⟩)
       | exact baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
       | apply checkAppExact
         · roseCheck
         · roseCheck
         · exact ⟨rfl,by decide⟩
         · exact ⟨rfl,rfl⟩
       | apply checkPiExact
         · roseCheck
         · roseCheck
         · familyImaxFact
         · rfl))
  unless (← getGoals).isEmpty do throwError "Rose typing left a premise"
  let h ← instantiateMVars m
  unless ← Meta.isDefEq (← Meta.inferType h) target do
    throwError "typing mismatch, obtained {← Meta.inferType h}, expected {target}"
  goal.assign h
  setGoals otherGoals

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000 in
theorem checkNode : ∃ t, Check mid.1 mid.2 (.pi children rose) t := by
  apply Exists.intro
  case h => roseCheck

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000 in
theorem checkRec : ∃ t, Check mid.1 mid.2 recType t := by
  apply Exists.intro
  case h => roseCheck

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000 in
theorem checkAux : ∃ t, Check mid.1 mid.2 auxType t := by
  apply Exists.intro
  case h => roseCheck

end VLean.FamilySoundness.NestedRose
