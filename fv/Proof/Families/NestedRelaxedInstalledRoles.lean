import Proof.Families.NestedRelaxedRoleSlots
import Proof.Families.NestedRelaxedAutoSlots
import Proof.Families.NestedRelaxedBundleAgreements
import Proof.Families.NestedRelaxedMetadata
import Proof.TermAdmission.NestedHistoryInstall
import Proof.Families.NestedFinishRename

/-!
# The preceding history's annotation roles at the installed environment

The relaxed iota check reads the annotation roles in the environment the block's installation produces: the
prefix environment with the block's constants and projection tables pushed
(`s.env.pushDelta (blockConstants shape) tables`). The roles of the preceding history are those of the prefix
(`annotationRoles_prefix`, from the prefix's admission) and survive the installation, which pushes only
constants under the block's own names, all vacant in the prefix environment (`block_vacant`): the block's
constants are named by the public records (`blockConstants_names_mem`, `nestedRecordNames`, at the shape
`shapeAt` the records read as, `readBlock_relaxed`). No checker run is assumed, and the installed
projection tables play no part in lookups.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedInstalledRoles
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
  VLean.TermAdmission
open VLean.Core.Families.Nested.PublicCheck (indexNames)
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedRelaxedAutoSlots (annotationRoles_prefix)
open VLean.FamilySoundness.NestedRelaxedAnnotationRoles (annotationRoles_keeps)
open VLean.FamilySoundness.NestedPublicIota (AnnotationRoles)
open VLean.FamilySoundness.NestedPublicBridge (records)

section Block
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List Declaration} {Γ₀ before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base) (ready : s.NestedReady)

include cert full seen in
/-- **The block's constants are fresh in the prefix environment.** -/
theorem blockConstants_fresh :
    ∀ c ∈ ConLeche.blockConstants (shapeAt (HN xs base) p w.sort), s.env.find? c.name = none := by
  intro c hc
  have hread := VLean.FamilySoundness.NestedPublicShape.readBlock_relaxed cert (HN xs base)
    (hn_inj full base)
  obtain ⟨b, hb, hbn⟩ := ConLeche.Model.blockConstants_names_mem hread c.name (List.mem_map_of_mem hc)
  have named : b.name ∈ (records p (HN xs base)).map (·.name) := List.mem_map_of_mem hb
  rw [nestedRecordNames] at named
  obtain ⟨d, hd, hdn⟩ := List.mem_map.mp named
  rw [← hbn, ← hdn]
  exact block_vacant cert full seen base s d hd

include cert full seen in
/-- **The installation keeps the prefix's lookups.** -/
theorem keeps_installed (Q : List ConLeche.ProjTable) :
    Keeps s.env (s.env.pushDelta (ConLeche.blockConstants (shapeAt (HN xs base) p w.sort)) Q) :=
  VLean.FamilySoundness.NestedCheckedInstall.keeps_pushDelta (blockConstants_fresh cert full seen base s)

include cert full suffix previous seen ready in
/-- **The annotation roles of the preceding history at the installed environment**, for any installed
projection tables. The `autoParam` witnesses are stored in the prefix model (`NestedReady`). -/
theorem annotationRoles_installed (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i)
    (Q : List ConLeche.ProjTable) :
    AnnotationRoles (Reserved.annotations (canonical prior)) r
      (s.env.pushDelta (ConLeche.blockConstants (shapeAt (HN xs base) p w.sort)) Q).find? :=
  by
  have agree := s.agreements.environment
  have stored : ∀ q, Declaration.nested q ∈ prior →
      VLean.FamilySoundness.NestedSourcesBridge.GroupStored (HN xs base) s.env before
        (SourceGroup.ofBlock q.original) := fun q hq =>
    VLean.FamilySoundness.NestedSourcesBridge.groupStored_of_history previous s ready
      (List.mem_filterMap.mpr ⟨.nested q, hq, rfl⟩)
  have roles : AnnotationRoles (Reserved.annotations (canonical prior)) r s.env.find? :=
    annotationRoles_prefix full suffix previous _ agree stored hr
  have keep := keeps_installed cert full seen base s Q
  refine annotationRoles_keeps roles ?_
  intro x ci h
  exact keep x ci h

include cert full suffix previous seen ready in
/-- **The same at the renamed tables** of the witness. -/
theorem annotationRoles_installed_tables (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) :
    AnnotationRoles (Reserved.annotations (canonical prior)) r
      (s.env.pushDelta (ConLeche.blockConstants (shapeAt (HN xs base) p w.sort))
        (w.tables.map (VLean.FamilySoundness.NestedFinishRename.renameTable r))).find? :=
  annotationRoles_installed cert full suffix previous seen base s ready r hr _

end Block

end VLean.FamilySoundness.NestedRelaxedInstalledRoles
