import Proof.EndToEnd.Selection.Formation
import Proof.EndToEnd.Selection.FamilyPins
import Proof.EndToEnd.Selection.FamilyTransfer
import Proof.EndToEnd.Selection.Support

/-! Replay the original admission of a direct or staged block. The archive
supplies the judgments available at that point in the schedule. The mask
restricts the implicit constant observations to the smaller history and the
block's own slots. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History K.AxiomSets
open K.Family

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {b : Batch key params log} {bound : List J0.Digest}
  {B : Core.Families.Block}

def AtOrigin (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (Δ : Context) (p : PublicBlock) : Prop :=
  ∀ {n}, Reuse.DeclaredBlock b ids n p → Available b ids bound Δ n.val

theorem replay_ordinary (env : SelectionSetup key params log ids)
    (full : Admitted ids log ds Γ) (selected : Selection ds kept Δ)
    (logged : SetupLogged params log) (mem : Declaration.family B ∈ ds)
    (from_ : Introduced b ids ds kept (.family B))
    (past : AtOrigin b ids bound Δ ⟨B, []⟩)
    (fresh : ∀ e ∈ B.entries, Fresh Δ e.constant.index)
    (terms : BlockTerms (HasType Δ) ⟨B, []⟩) :
    Selection ds (.family B :: kept) (published (Reserved.roles (canonical kept)) Δ B) := by
  obtain ⟨backed,prior,Ω,inc,old,inputs,origin⟩ := from_
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  have layout := env.layout
  have setup := env.setup
  have checks := env.rules.packages
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  cases origin with
  | direct front s finish facts =>
    have suffix := Recursors.Direct.suffix_of_links layout setup checks.direct checks.directHeader
      env.rules.linked s
    apply add_family env full selected mem (b.direct_rows ids layout setup checks s)
      (s.bound layout setup checks.direct) s.labels fresh
    intro h auth
    have mask : ∀ i, familyMask Δ s.block i = true ↔ Stage.Scope Δ s.block i :=
      fun _ => familyMask_eq
    have visible := FamilyPins.allows small mask s.labels suffix (ds := prior) facts.authentic
    have eligible := direct_eligible env small s (past (.direct s)) logged (ds := prior) facts.authentic mask
    have staged := b.direct_judgments_masked layout setup checks env.rules.retain env.rules.named
      backed front s finish facts.fresh auth eligible (familyMask_own _ _)
      (inputs (List.suffix_refl _) old (List.suffix_refl _) small visible)
    exact transfer_family ids params log (b.counts ids) old.reaches full.reaches selected inc
      facts.fresh fresh mask terms.ordinary (s.pinnedStep layout setup checks.direct backed families
        suffix staged)
  | @staged _ _ _ r es front row sealed finish facts =>
    let B := b.familyBlock ids r es
    have suffix := b.staged_suffix ids layout setup
      ⟨checks.stagedHeader, checks.staged.assembly.seal_, checks.interfaces.inventory⟩ env.rules.linked sealed
    apply add_family env full selected mem (b.staged_rows ids layout setup checks row sealed)
      (b.family_bound ids layout setup sealed.rows) (b.family_labels ids) fresh
    intro h auth
    have mask : ∀ i, familyMask Δ B i = true ↔ Stage.Scope Δ B i := fun _ => familyMask_eq
    have visible := FamilyPins.allows small mask (b.family_labels ids) suffix (ds := prior) facts.authentic
    have eligible := staged_eligible env small row sealed (past (.staged row sealed)) logged
      (ds := prior) facts.authentic mask
    have staged := b.staged_judgments_masked layout setup checks env.rules.retain env.rules.named
      backed env.rules.providers front row sealed finish facts.fresh auth eligible (familyMask_own _ _)
      (inputs (List.suffix_refl _) old (List.suffix_refl _) small visible)
    let temp := K.Judgment.masked (Stage.base Ω ids params log (b.counts ids)) (familyMask Δ B)
    apply transfer_family ids params log (b.counts ids) old.reaches full.reaches selected inc
      facts.fresh fresh mask terms.ordinary (after := published (Reserved.roles h) temp B)
    obtain ⟨_, replay⟩ := setup.replay
    exact Assembly.family_step checks.staged.assembly layout.points.slots b.evaluated replay b.logged
      setup.good (backed.levels layout setup checks.staged.levels) (fun _ x => x)
      (b.local_injective ids layout setup checks.staged.ids families) row sealed
      (Assembly.annotated_of_pinned b ids setup _) (b.family_indices ids layout setup sealed.rows)
      (b.family_names ids layout setup sealed.rows) suffix staged

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.replay_ordinary
