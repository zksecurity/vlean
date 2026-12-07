/- The canonical subtraction, multiplication and comparison declarations and
their dependencies. These are the additional records that con-leche's guards
can require before an admitted bitwise or shift operation appears. -/
import Proof.TermAdmission.Auxiliary
import ConLeche.Model.IndTier
import ConLeche.Frontend.Prelude
import Lean

namespace VLean.TermAdmission.ArithmeticGuards
open ConLeche ConLeche.Frontend ConLeche.Model

def names : List Name := [natSubName, natMulName, natBleName, boolTrueName, boolFalseName]

/-- The complete intersection of the reserved list and this environment. -/
def protectedNames : List Name :=
  [natName,natZeroName,natSuccName,boolTrueName,boolFalseName,eqName,
   natAddName,natBleName,natSubName,natMulName,quotName,quotMkName,quotLiftName,quotIndName,quotSoundName]

/-- Selection only supplies data. The kernel checks the entire resulting
declaration fold and the lookups in its output below. -/
private def dependencies : Except (CheckError × Nat) (Array Declaration) := do
  let pre ← builtinPreludeE
  let raw ← parseExportD (include_str "../../../tests/lean/NatArithmetic.ndjson")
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
    | .ok E => Core.Admission.Reserved.protectedNames.all fun k =>
        (E.find? k).isSome == protectedNames.contains k
    | .error _ => false) = true := by cbv

/-- The actual checker output, shared with the record correspondence check. -/
noncomputable def environment : Env := run.toOption.getD .empty

/-- The accepted fold stores precisely the listed protected declarations.
Every other protected name is absent from the same covered environment. -/
theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V environment, LfpCover m [] ∧
      ∀ k ∈ Core.Admission.Reserved.protectedNames, (environment.find? k).isSome = protectedNames.contains k := by
  have ok := accepted
  cases h : run with
  | error msg => simp [h] at ok
  | ok E =>
    rw [h] at ok
    obtain ⟨m,cover⟩ := (checkDeclsPure_inv (indTier (V := V)) h).model
    have eq : environment = E := by unfold environment; rw [h]; rfl
    rw [eq]
    exact ⟨m,cover,fun k hk => beq_iff_eq.mp (List.all_eq_true.mp ok k hk)⟩

/-- The checker run supplies the model and the complete supported-name
test. Only the comparison with the source export and the separate family
installer remain when instantiating the general induction with this closure. -/
theorem history {V : Type _} [ConLeche.SetTheory V] {xs Γ a}
    (admitted : Core.Admission.Admits xs Γ) (real : Realizers V xs a)
    (records : pointRecordsOK environment)
    (supported : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Core.Admission.Reserved.protectedNames →
      PointInstallName p.name ∨ p.name ∈ protectedNames)
    (families : FamilyExtensions V xs a environment) (noNested : NoNested xs) :
    Nonempty (HistoryModel V xs Γ (historyNames xs (environment.consts.map (·.name))) a environment) := by
  obtain ⟨m,cover,pins⟩ := modeled V
  apply (CanonicalAuxiliary.ofChecks m cover records).history admitted real _ families noNested
  intro p mem pin
  exact (supported p mem pin).imp_right fun key => (pins _ pin).trans (List.contains_iff_mem.mpr key)

end VLean.TermAdmission.ArithmeticGuards
