/- The canonical closure of Nat.pred, add, sub, mul, pow, beq and ble, with the
pinned con-leche prelude, checked by the pure kernel model. Selection takes the
declarations of tests/lean/NatArithmetic.ndjson reachable from these names, in
export order, and the checker validates the whole fold; nothing about the
selection is trusted. Besides the seven arithmetic records and Bool's two
constructors, the closure installs these families (export order): Eq, Nat,
Empty, False, And, Bool, PUnit, PProd, OfNat, with Quot's five records and the
auxiliary Nat.below, Nat.brecOn(.go), Nat.casesOn, Unit, Unit.unit,
instOfNatNat, and the compiler matchers and _f helpers of beq, mul, pow, add,
sub and ble. Nat.pred is not a reserved name, so it is checked separately. -/

import Proof.TermAdmission.Auxiliary
import ConLeche.Model.IndTier
import ConLeche.Frontend.Prelude
import Lean

namespace VLean.TermAdmission.StructuralPrelude
open ConLeche ConLeche.Frontend ConLeche.Model

def names : List Name :=
  [natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, boolTrueName, boolFalseName]

/-- The complete intersection of the reserved list and this environment. -/
def protectedNames : List Name :=
  [natName,natZeroName,natSuccName,boolTrueName,boolFalseName,eqName,
   natAddName,natSubName,natMulName,natPowName,natBeqName,natBleName,
   quotName,quotMkName,quotLiftName,quotIndName,quotSoundName]

/-- Selection only supplies data. The kernel checks the entire resulting
declaration fold and the lookups in its output below. -/
def dependencies : Except (CheckError × Nat) (Array Declaration) := do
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
def declarations : List Declaration := guardDeclarations%
end


private def run := checkDeclsPure .verified (pureOps .verified) [] declarations

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 50000000 in
private theorem accepted : (match run with
    | .ok E => (Core.Admission.Reserved.protectedNames.all fun k =>
        (E.find? k).isSome == protectedNames.contains k) &&
        (E.find? natPredName).isSome && names.all fun k => (E.find? k).isSome
    | .error _ => false) = true := by cbv

/-- The actual checker output, shared with the record correspondence check. -/
noncomputable def environment : Env := run.toOption.getD .empty

/-- The accepted fold stores precisely these protected declarations.
Every other protected name is absent from the same covered environment. -/
theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V environment, LfpCover m [] ∧
      (∀ k ∈ Core.Admission.Reserved.protectedNames, (environment.find? k).isSome = protectedNames.contains k) ∧
      (environment.find? natPredName).isSome = true ∧ ∀ k ∈ names, (environment.find? k).isSome = true := by
  have ok := accepted
  cases h : run with
  | error msg => simp [h] at ok
  | ok E =>
    rw [h] at ok
    obtain ⟨m,cover⟩ := (checkDeclsPure_inv (indTier (V := V)) h).model
    have eq : environment = E := by unfold environment; rw [h]; rfl
    rw [eq]
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨⟨all,pred⟩,present⟩ := ok
    exact ⟨m,cover,fun k hk => beq_iff_eq.mp (all k hk),pred,fun k hk => present k hk⟩

/-- The checker run supplies the model and the complete supported-name
test. Only the comparison with the source export and the separate family
installer remain when instantiating the general induction with this closure. -/
theorem history {V : Type _} [ConLeche.SetTheory V] {xs Γ a}
    (admitted : Core.Admission.Admits xs Γ) (real : Realizers V xs a)
    (records : pointRecordsOK environment)
    (supported : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Core.Admission.Reserved.protectedNames →
      PointInstallName p.name ∨ p.name ∈ protectedNames)
    (families : FamilyExtensions V xs a environment) :
    Nonempty (HistoryModel V xs Γ (historyNames xs (environment.consts.map (·.name))) a environment) := by
  obtain ⟨m,cover,pins,_⟩ := modeled V
  apply (CanonicalAuxiliary.ofChecks m cover records).history admitted real _ families
  intro p mem pin
  exact (supported p mem pin).imp_right fun key => (pins _ pin).trans (List.contains_iff_mem.mpr key)

end VLean.TermAdmission.StructuralPrelude
