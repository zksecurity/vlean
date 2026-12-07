import Proof.Families.NestedRoseAdmission
import Proof.TermAdmission.UserListElimination
import Proof.Families.ExampleLevels

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.PublicTyping
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open Core.Families.Example
open Core.Recursive (baseFull)

abbrev mid := typedStage
abbrev v : Level := .param 0
abbrev nilType : Expr := .pi (.sort one) (.app (.const 0 [.zero]) (.bvar 0))
abbrev consType : Expr := .pi (.sort one) (.pi (.bvar 0)
  (.pi (.app (.const 0 [.zero]) (.bvar 1)) (.app (.const 0 [.zero]) (.bvar 2))))

theorem listTyped : Check mid.1 mid.2 (.const 0 [.zero]) (.pi (.sort one) (.sort one)) :=
  baseFull (.check_const 0 1 0 _ _ _ rfl (.inl (.inl (.inl VLean.TermAdmission.UserListElimination.typedFormer)))
    VLean.TermAdmission.UserListElimination.substFormer ⟨rfl,rfl⟩)

theorem nilTyped : Check mid.1 mid.2 (.const 1 [.zero]) nilType :=
  baseFull (.check_const 1 1 0 _ _ _ rfl (.inl (.inl (.inl VLean.TermAdmission.UserListElimination.typedNil)))
    VLean.TermAdmission.UserListElimination.substNil ⟨rfl,rfl⟩)

theorem consTyped : Check mid.1 mid.2 (.const 2 [.zero]) consType :=
  baseFull (.check_const 2 1 0 _ _ _ rfl (.inl (.inl (.inl VLean.TermAdmission.UserListElimination.typedCons)))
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

theorem checkLamExact {a b T : Expr} {u : Level}
    (dom : Check mid.1 mid.2 a (.sort u))
    (body : Check mid.1 mid.2 (plug [.fvar (Expr.lam a b).fvb a] 0 b) T)
    (cl : closedPair (.lam a b) (.pi a (bind (Expr.lam a b).fvb 0 T)))
    (scope : agrees (Expr.lam a b).fvb a T)
    (bound : (bind (Expr.lam a b).fvb 0 T).fvb ≤ (Expr.lam a b).fvb) :
    Check mid.1 mid.2 (.lam a b) (.pi a (bind (Expr.lam a b).fvb 0 T)) := by
  have lbr : b.lbr ≤ 1 := by
    have H := cl.1
    change max a.lbr (b.lbr - 1) = 0 at H
    omega
  exact baseFull (.check_lam _ _ _ _ _ _ _ _ (Nat.le_refl _) (plugCorrect _ rfl _ 0 lbr)
    dom (.inl rfl) body (bindCorrect _ _ _ _ scope) bound cl)

local syntax "roseCheck" : tactic
open Lean Elab Tactic in
local elab_rules : tactic | `(tactic| roseCheck) => withMainContext do
  let goal ← getMainGoal
  let otherGoals := (← getGoals).tail
  let target ← goal.getType
  let normalized ← Meta.whnf target
  let args := normalized.getAppArgs
  let some fact := args.back? | throwError "not a checking fact: {normalized}"
  let fact ← Meta.whnf fact
  let args₂ := fact.getAppArgs
  unless fact.getAppFn.constName? == some ``VLean.Core.Recursive.Fact.check && args₂.size == 2 do
    throwError "not a checking fact: {normalized}"
  let w ← Meta.mkFreshExprMVar (some (← Meta.inferType args₂[1]!))
  -- Normalize the opened syntax once. Repeating reductions of nested `plug`
  -- expressions during each unification is much more expensive.
  let e ← Meta.reduce args₂[0]!
  let fact' := mkAppN fact.getAppFn ((args₂.set! 0 e).set! 1 w)
  let m ← Meta.mkFreshExprSyntheticOpaqueMVar (mkAppN normalized.getAppFn (args.set! (args.size-1) fact'))
  setGoals [m.mvarId!]
  let tac ← match e.getAppFn.constName? with
   | some ``VLean.Expr.app => `(tactic| (
       apply checkAppExact
       · roseCheck
       · roseCheck
       · exact ⟨rfl,by decide⟩
       · exact ⟨rfl,rfl⟩))
   | some ``VLean.Expr.pi => `(tactic| (
       apply checkPiExact
       · roseCheck
       · roseCheck
       · familyImaxFact
       · rfl))
   | some ``VLean.Expr.lam => `(tactic| (
       apply checkLamExact
       · roseCheck
       · roseCheck
       · exact ⟨rfl,rfl⟩
       · simp [Example.agrees, Expr.fvb, Example.plug, Example.bind, apps]
       · decide))
   | some ``VLean.Expr.sort => `(tactic| exact baseFull (.check_sort _ ⟨rfl,rfl⟩))
   | some ``VLean.Expr.fvar => `(tactic| exact baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
   | some ``VLean.Expr.const => `(tactic|
      first | exact roseTyped | exact listTyped | exact nilTyped | exact consTyped | exact nodeTyped | exact recTyped | exact auxTyped)
   | _ => throwError "not a public Rose term: {e}"
  evalTactic tac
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem publicChecks : PublicChecks := by
  constructor
  · exact Shadow.formedFormer _
  · apply Exists.intro
    case h => roseCheck
  · exact checkNode
  · exact checkRec
  · exact checkAux
  · apply Exists.intro
    case h => roseCheck
  · apply Exists.intro
    case h => roseCheck
  · apply Exists.intro
    case h => roseCheck

theorem reaches : Admits (.nested block :: history) after := reachesOfChecks publicChecks

/-- The actual raw admission and the checked public model concern the same
published records. The auxiliary nil equation fires on the old constructor. -/
theorem reachesWithModel (V : Type _) [ConLeche.SetTheory V] :
    Admits (.nested block :: history) after ∧
    Red after.1 after.2 auxCall nilBranch ∧
    ∃ (oldModel : ConLeche.Model.EnvModel V listEnv) (model : ConLeche.Model.EnvModel V roseEnv),
      ConLeche.Semantics.BlockRun listEnv (NestedPublicBridge.records block names) roseShape roseEnv ∧
      ConLeche.Sem.AgreeOn listEnv oldModel.M model.M ∧
      VLean.TermAdmission.PublishedTypes V after names roseEnv model := by
  obtain ⟨oldModel,model,run,agree,_,_⟩ := extendingModel V
  exact ⟨reaches,auxNilReduces,oldModel,model,translatedRecords.symm ▸ run,agree,publishedTypes V model⟩

open ConLeche in
def checkedTranslation : Except CheckError Env :=
  checkDecl .verified (pureOps .verified) [] listEnv
    (VLean.TermAdmission.inputNested
      (VLean.TermAdmission.inputNames (.nested block :: history)) block)

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 8000000 in
/-- At the checked list prefix, con-leche accepts the exact nested declaration
that the public reader emits, with ordinary inductive metadata and an
extra recursor in the same `indDecl`. -/
theorem acceptsPublicTranslation :
    ∃ E, checkedTranslation = .ok E ∧
      (E.find? (roseName.str "rec")).isSome = true ∧
      (E.find? (roseName.str "rec_1")).isSome = true := by
  exact ⟨checkedTranslation.toOption.getD .empty,by cbv,by cbv,by cbv⟩

end VLean.FamilySoundness.NestedRose.PublicTyping
