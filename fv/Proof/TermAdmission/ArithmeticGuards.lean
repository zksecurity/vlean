/- The canonical subtraction, multiplication and comparison declarations and
their dependencies. These are the additional records that con-leche's guards
can require before an admitted bitwise or shift operation appears. -/
import ConLeche.Model.IndTier
import ConLeche.Frontend.Prelude
import Lean

namespace VLean.TermAdmission.ArithmeticGuards
open ConLeche ConLeche.Frontend ConLeche.Model

def names : List Name := [natSubName, natMulName, natBleName, boolTrueName, boolFalseName]

/-- Selection only supplies data. The kernel checks the entire resulting
declaration fold and the lookups in its output below. -/
private def dependencies : Except (CheckError × Nat) (Array Declaration) := do
  let pre ← builtinPreludeE
  let raw ← parseExportD (include_str "../../fixtures/NatArithmetic.ndjson")
  let mut wanted := names
  let mut selected := #[]
  for d in raw.decls.reverse do
    if d.names.any wanted.contains then
      selected := selected.push d
      wanted := d.usedConsts.toList ++ wanted
  return preparePrelude pre selected.reverse

section
deriving instance Lean.ToExpr for ConLeche.Name
deriving instance Lean.ToExpr for ConLeche.Level
deriving instance Lean.ToExpr for ConLeche.Literal
deriving instance Lean.ToExpr for ConLeche.Expr
deriving instance Lean.ToExpr for ConLeche.ConstantVal
deriving instance Lean.ToExpr for ConLeche.IndCaps
deriving instance Lean.ToExpr for ConLeche.RecRuleFire
deriving instance Lean.ToExpr for ConLeche.RecRule
deriving instance Lean.ToExpr for ConLeche.ReducibilityHint
deriving instance Lean.ToExpr for ConLeche.ConstantInfo
deriving instance Lean.ToExpr for ConLeche.QuotKind
deriving instance Lean.ToExpr for ConLeche.Declaration

open Lean in
elab "guardDeclarations%" : term => do
  match dependencies with
  | .error msg => throwError "reading arithmetic guard declarations: {repr msg}"
  | .ok ds => return Lean.toExpr ds.toList

set_option maxRecDepth 100000 in
private def declarations : List Declaration := guardDeclarations%
end

private def run := checkDeclsPure .verified (pureOps .verified) [] declarations

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 50000000 in
private theorem accepted : (match run with
    | .ok E => names.all (fun k => (E.find? k).isSome)
    | .error _ => false) = true := by cbv

/-- This particular environment has a covered model and all five guard
dependencies. Its existence uses the kernel-checked accepting run. -/
theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ (E : Env) (m : EnvModel V E), LfpCover m [] ∧ ∀ k ∈ names, (E.find? k).isSome = true := by
  have ok := accepted
  cases h : run with
  | error msg => simp [h] at ok
  | ok E =>
    rw [h] at ok
    obtain ⟨m,cover⟩ := (checkDeclsPure_inv (indTier (V := V)) h).model
    exact ⟨E,m,cover,List.all_eq_true.mp ok⟩

end VLean.TermAdmission.ArithmeticGuards
