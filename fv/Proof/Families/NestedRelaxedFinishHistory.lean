import Proof.Families.NestedRelaxedFinishBridge
import Proof.Families.NestedRelaxedDeclarationGuards
import Proof.Families.NestedRelaxedGeneratorBridge
import Proof.Families.NestedRelaxedStructuralAgreements

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedFinishHistory
open ConLeche VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Admission VLean.TermAdmission VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedRelaxedFinishBridge
open VLean.FamilySoundness.NestedRelaxedDeclarationGuards
open VLean.FamilySoundness.NestedRelaxedGeneratorBridge
open VLean.FamilySoundness.NestedRelaxedStructuralAgreements
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedRelaxedLeaves
open VLean.FamilySoundness.NestedPublicShape
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedPublicIota
open VLean.FamilySoundness.NestedPublicInferenceRun
open VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedFinishRename
open VLean.FamilySoundness.NestedLiteralFinish
open VLean.FamilySoundness.NestedInferredStages
open VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralBlock

section History
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List VLean.Core.Admission.Declaration} {Γ₀ before : VLean.Core.Families.Context}
  {groups : List SourceGroup} {p : PublicBlock} {roles : VLean.Core.Families.Roles}
  {ann : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : VLean.Core.Families.Context}
  (cert : PublicCheck.RelaxedCertificate roles ann groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : VLean.Core.Admission.Declaration.nested p ∈ xs) (base : Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base)
  (r : Name → Name) (hr : ∀ i, r (PublicCheck.indexNames.constant i) = (HN xs base).constant i)

include cert full suffix previous seen hr in
theorem projections_of_relaxed (ready : s.NestedReady) :
    blockTables (shapeAt (HN xs base) p w.sort) (shapeAt (HN xs base) p w.sort).members =
        some (w.tables.map (renameTable r)) ∧
      ∀ t ∈ w.tables.map (renameTable r),
        ProjectionLiteral (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) t := by
  have A := agreement_ctor cert full suffix previous seen base s ready r hr w.sort
    (PublicCheck.formals p.original.numUniverses)
  have fresh : ∀ m ∈ (PublicCheck.shape p w.sort).members,
      s.env.find? (r m.declared.name) = none := by
    intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    change s.env.find? (r (PublicCheck.indexNames.constant m0.former.index)) = none
    rw [hr]
    apply block_vacant cert full seen base s
    have hf : m0.former ∈ VLean.FamilySoundness.NestedStagedTypes.Fc p := by
      rw [VLean.FamilySoundness.NestedStagedTypes.Fc,
        VLean.FamilySoundness.NestedStagedTypes.formers_const]
      exact List.mem_map_of_mem hm0
    exact VLean.FamilySoundness.NestedStagedTypes.Fc_mem hf
  have proj := relaxed_projections cert s.model s.agreements.environment
    (keeps_ctor cert full seen base s w.sort) A.types s.model.wf (ctorEnv_tables _ _ _) fresh
  simpa only [shape_renamed hr p w.sort] using proj

include cert full suffix previous seen hr in
theorem indices_of_relaxed (ready : s.NestedReady) :
    ∀ m ∈ (shapeAt (HN xs base) p w.sort).members, ∃ fvs rest,
      openPisAtFvars ((shapeAt (HN xs base) p w.sort).nP + m.nIdx) m.cvT.type 0 = some (fvs, rest) ∧
      IndicesTyped (TermInfer RunCmp)
        (formerEnv s.env (shapeAt (HN xs base) p w.sort) w.sort
          (blockIsRec (shapeAt (HN xs base) p w.sort)))
        (shapeAt (HN xs base) p w.sort).nP fvs := by
  have A := agreement_former cert full suffix previous seen base s ready r hr w.sort
    (blockIsRec (shapeAt (HN xs base) p w.sort)) (PublicCheck.formals p.original.numUniverses)
  have typed := fun d e ty h => A.termInfer s.model s.agreements.environment
    (keeps_former cert full seen base s w.sort (blockIsRec (shapeAt (HN xs base) p w.sort)))
    (d := d) (e := e) (ty := ty) h
  have hi := relaxed_indices_renamed cert typed
  rw [show (shapeAt (HN xs base) p w.sort).nP = (PublicCheck.shape p w.sort).nP from rfl]
  simpa only [shape_renamed hr p w.sort] using hi

include cert previous hr in
theorem iota_of_relaxed (hg : groups = sourceGroups prior) (ready : s.NestedReady)
    (inj : Function.Injective r)
    (annotations : AnnotationRoles ann r
      (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
        (w.tables.map (renameTable r))).find?) :
    ∀ rc ∈ (shapeAt (HN xs base) p w.sort).recs, ∀ (i : Nat) rule, rc.rules[i]? = some rule →
      RulePartsLiteral (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
        (w.tables.map (renameTable r))).find? rc.cvR rc.mI rc.rP i
        {rule with fire := recFire (shapeAt (HN xs base) p w.sort) rc} := by
  have ctors := installed_ctor_lookup previous src hg base s ready r hr inj
    (PublicCheck.shape p w.sort) w.tables (w.tables.map (renameTable r))
  rw [shape_renamed hr p w.sort] at ctors
  have parts := blockRulePartsAt_rename annotations ctors (PublicCheck.shape p w.sort) cert.iota
  simpa only [shape_renamed hr p w.sort] using parts

end History
end VLean.FamilySoundness.NestedRelaxedFinishHistory
