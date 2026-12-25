import Proof.K.History.Reuse.Fresh
import Proof.K.History.Reuse.Ordinary
import Proof.K.History.Reuse.Nested
import Proof.K.History.Evidence.DirectFields
import Proof.K.History.Evidence.NestedFields
import Proof.K.History.Evidence.Producers
import Proof.K.History.Evidence.RuleCount
import Proof.K.History.Evidence.OwnerParent
import Proof.EndToEnd.Readback.Recursors.Direct
import Proof.EndToEnd.Readback.Recursors.Staged
import Proof.EndToEnd.Readback.Recursors.Nested
import Proof.K.Slot.FamilyIds
import Proof.K.History.Evidence.Retention
import Proof.K.History.Evidence.DirectRules
import Proof.K.History.Evidence.StagedRules
import Proof.K.History.Evidence.NestedRules
import Proof.K.History.Direct
import Proof.K.History.NestedPackage
import Proof.K.History.Quotient
import Proof.K.History.Staged

/-! The package step of the admission history. Every package is served
by a declaration in the old history or by checking its admission at the
current cut. Earlier packages remain available after each extension. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core Core.Admission Core.Families

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {ds : List Declaration} {Γ : Context} {limit n : Nat}

structure PackageChecks (key : OracleCircuit) : Prop where
  interfaces : Slot.FamilyIds.Checks key
  spans : Quotient.checkSpans key = true
  staged : StagedChecks key
  direct : Direct.Checks key
  nested : NestedChecks key
  parents : Family.Parent.ParentChecks key
  directHeader : EndToEnd.Recursors.Direct.checkInventory key = true
  stagedHeader : EndToEnd.Recursors.checkHeader key = true
  recursorNames : Nested.Formation.NameChecks key
  recFields : Family.RecFields.Checks key
  dataFields : Family.DataFields.checkInventory key = true
  contributions : Family.RuleFields.checkInventory key = true
  terms : Family.Relative.checkInventory key = true
  admissions : Family.Common.checkInventory key = true
  memberTypes : Family.MemberType.checkInventory key = true
  rulePlans : RuleImport.checkInventory key = true

theorem PackageChecks.common (checks : PackageChecks key) : Family.Common.Checks key :=
  ⟨⟨checks.terms, checks.contributions, checks.interfaces.inventory, checks.interfaces.sealed⟩,
    checks.parents, checks.admissions⟩

theorem PackageChecks.reuse (checks : PackageChecks key) : Reuse.Checks key :=
  ⟨checks.common, checks.interfaces, checks.nested.arities, checks.memberTypes⟩

theorem PackageChecks.fields (checks : PackageChecks key) : FieldChecks key :=
  ⟨checks.interfaces, checks.nested.arities, checks.nested.ranks,
    checks.dataFields, checks.recFields⟩

theorem PackageChecks.evidence (checks : PackageChecks key) : EvidenceChecks key := by
  have rows := checks.parents.rows
  simp only [Family.Parent.checkInventory, Bool.and_eq_true] at rows
  exact ⟨checks.staged.assembly, checks.staged.ids, checks.stagedHeader, checks.interfaces,
    checks.nested.arities, rows.1.1.1⟩

theorem PackageChecks.directEvidence (checks : PackageChecks key) : Direct.EvidenceChecks key :=
  ⟨checks.direct, checks.directHeader, checks.parents, checks.interfaces, checks.nested.arities⟩

/-- These facts describe the checked rows before deciding whether to reuse
an earlier declaration or to admit the block for the first time. -/
def OrdinaryRows (B : Core.Families.Block) : Prop :=
  BlockEvidence ids log B ∧ FamilyFields ids log B ∧ FamilyRules b ids B ∧
  Reuse.Placed b ids ⟨B, []⟩

theorem direct_rows (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (s : Direct.Decoded b ids) : b.OrdinaryRows ids s.block := by
  have counts : b.CountsRules := b.countsRules layout setup checks.recFields checks.contributions
  have e := s.evidence layout setup checks.directEvidence
  have f := s.fields layout setup checks.directEvidence checks.dataFields checks.recFields
  have t := s.rules layout setup checks.directEvidence checks.contributions counts
  obtain ⟨ls, slots⟩ := Reuse.direct_reuse layout setup checks.directEvidence s
  have block : Reuse.Placed b ids ⟨s.block, []⟩ := ⟨.ordinary e f ls t, slots⟩
  exact ⟨e, f, t, block⟩

theorem staged_rows (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    {i r es} (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    b.OrdinaryRows ids (b.familyBlock ids r es) := by
  have counts : b.CountsRules := b.countsRules layout setup checks.recFields checks.contributions
  have e := b.staged_evidence ids layout setup checks.evidence row sealed
  have f := b.staged_fields ids layout setup checks.evidence checks.dataFields checks.recFields row sealed
  have t := b.sealed_rules ids layout checks.interfaces.sealed checks.contributions counts sealed
  obtain ⟨ls, slots⟩ := Reuse.staged_reuse layout setup checks.evidence row sealed
  have block : Reuse.Placed b ids ⟨b.familyBlock ids r es, []⟩ := ⟨.ordinary e f ls t, slots⟩
  exact ⟨e, f, t, block⟩

/-- At the last cut, include exports even when no later row in this batch
asks for them. At a point declaration use only strictly earlier ranks. -/
structure Prefix (ids : Assignment) (ds : List Declaration) (Γ : Context) (limit n : Nat) :
    Prop where
  cut : b.Cut limit
  reaches : n < limit ∨ limit = 2 ^ 28 ∧ n = limit
  valid : Admitted ids log ds Γ
  imports : Supplies ids log ds b.events
  before : b.Earlier ids ds limit
  past : b.Covered ids ds n

/-- The obligations on a new block concern its own slots, staging
contexts and the history it extends. Selection of the export, recovery
of its block and interpretation of its rules are done here. -/
structure PackageInputs (ids : Assignment) : Prop where
  staged : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {i r es},
    Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r →
    Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es →
    (cell r.cur 90).val ≤ n →
    (∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index) →
    b.StagedFacts ids ds Γ r es
  direct : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {x : Package b},
    x.Needed n → ∀ s : Direct.Decoded b ids, Direct.Serves x s → s.last.val ≤ n →
      (∀ e ∈ s.block.entries, Fresh Γ e.constant.index) → Direct.Facts ids ds Γ s
  nested : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {j r H},
    Nested.Header.Row key params b.w.publicValues b.w.traces b.events Nested.Header.hdr j r →
    Nested.Header.Recovers key params b.w.publicValues b.w.traces b.events r H →
    Nested.Publication.Certified b.events r → (cell r.cur 167).val ≤ n →
    (∀ c ∈ (b.nestedBlock ids H r).constants, Fresh Γ c.index) → b.NestedFacts ids ds Γ r H

theorem PackageChecks.owner (checks : PackageChecks key) : OwnerChecks key :=
  ⟨checks.staged, checks.evidence, checks.directEvidence, checks.nested, checks.fields⟩

/-- All six declaration lookups, using the history at this cut and
the exporting batches of its imports. -/
theorem metadata_of_history (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (named : EndToEnd.Pins.Named params ids)
    (retain : Retains key params ids log) (backed : Backing key params log b.events)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events) :
    b.Metadata ids Γ (temporary Γ ids params log (b.counts ids)) where
  names := named
  recData sent := b.recData_of_history layout setup checks.fields ok (ok.fields retain) sent
  indData sent := b.indData_of_history layout setup checks.fields ok (ok.fields retain) sent
  ctorData sent := b.ctorData_of_history layout setup checks.fields ok (ok.fields retain) sent
  recK sent := b.recK_of_history layout setup checks.fields ok (ok.fields retain) sent
  ctorOf sent := fun known => known.elim
    (b.ctorOf_of_history layout setup checks.nested.positions ok (ok.evidence retain)
      (ok.fields retain) sent)
    (b.ctorOf_of_parent layout setup checks.owner ok (ok.evidence retain) (ok.fields retain)
      imports sent)
  items := {
    localRule := fun item opens expr =>
      b.local_item layout setup checks.common ok (ok.rules retain) item opens expr
    importRule := fun item opens expr =>
      b.imported_item layout setup backed checks.common checks.rulePlans checks.nested.publication
        ok (ok.rules retain) item opens expr
  }

theorem conditions_of_observed (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (named : EndToEnd.Pins.Named params ids)
    (retain : Retains key params ids log) (policy : b.PointPolicy ids)
    (backed : Backing key params log b.events) : b.Conditions ids := by
  refine ⟨b.authorizes ids retain policy, fun ok imports =>
    ⟨_, b.pending_of_observed ids ?_ (b.observed_of_evidence ids layout setup checks.interfaces
      checks.nested.arities checks.recFields.blocks.requests checks.nested.ranks ok
      (ok.evidence retain) (b.metadata_of_history ids layout setup checks named retain backed
        ok imports))⟩⟩
  exact b.local_injective ids layout setup checks.nested.identity
    (b.familyIds layout setup checks.nested.identity.names checks.interfaces)

theorem step_of_packages (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (backed : Backing key params log b.events) (named : EndToEnd.Pins.Named params ids)
    (linked : EndToEnd.Recursors.Linked log ids)
    (retain : Retains key params ids log)
    (shared : b.Conditions ids) (inputs : b.PackageInputs ids)
    (cut : b.Cut limit) (reaches : n < limit ∨ limit = 2 ^ 28 ∧ n = limit) :
    b.StepAt ids limit n := by
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have le : n ≤ limit := reaches.elim Nat.le_of_lt (fun h => h.2.le)
  apply b.stepAt_of_grouped layout setup checks.nested.members checks.spans named
    (b.quotient_conditions ids retain) shared le
  intro ds Γ valid imports before past x air need
  have front : b.Prefix ids ds Γ limit n := ⟨cut, reaches, valid, imports, before, past⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at air
  have ev := valid.evidence retain
  have recorded := valid.fields retain
  have rules := valid.rules retain
  have placed := valid.placements retain
  have counts : b.CountsRules := b.countsRules layout setup checks.recFields checks.contributions
  have single : x.route.air = 213 ∨ x.route.air = 214 →
      ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later := by
    intro kind
    apply Direct.direct_package layout setup checks.direct backed named families valid x kind need le
    intro s served rank _
    obtain ⟨e, f, t, block⟩ := b.direct_rows ids layout setup checks s
    refine (block.fresh_or_covered layout setup checks.reuse valid placed (.ordinary rfl)).imp_right ?_
    intro fresh
    exact ⟨inputs.direct front need s served rank fun entry hit =>
        fresh _ (List.mem_append_left _ (List.mem_map.mpr ⟨entry, hit, rfl⟩)),
      (retain _ _).mpr ⟨ev.add_family e, recorded.add_family f, rules.add ⟨b, t⟩,
        placed.add ⟨b, block⟩⟩,
      EndToEnd.Recursors.Direct.suffix_of_links layout setup checks.direct checks.directHeader linked s⟩
  rcases air with staged | direct | ctor | nested
  · apply b.staged_package ids layout setup checks.staged backed named families valid x staged need
    intro i r es row sealed rank
    have keyChecks : EndToEnd.Recursors.StagedKey key :=
      ⟨checks.stagedHeader, checks.staged.assembly.seal_, checks.interfaces.inventory⟩
    obtain ⟨e, f, t, block⟩ := b.staged_rows ids layout setup checks row sealed
    refine (block.fresh_or_covered layout setup checks.reuse valid placed (.ordinary rfl)).imp_right ?_
    intro fresh
    exact ⟨inputs.staged front row sealed rank fun entry hit =>
        fresh _ (List.mem_append_left _ (List.mem_map.mpr ⟨entry, hit, rfl⟩)),
      (retain _ _).mpr ⟨ev.add_family e, recorded.add_family f, rules.add ⟨b, t⟩,
        placed.add ⟨b, block⟩⟩,
      b.staged_suffix ids layout setup keyChecks linked sealed⟩
  · exact single (.inl direct)
  · exact single (.inr ctor)
  · apply b.nested_package ids layout setup checks.nested named families valid imports shared before
      past le x nested need
    intro j r H row base cert rank
    have e := b.nested_evidence ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities
    have f := b.nested_fields ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities checks.dataFields checks.recFields checks.nested.certificate.formation.gates
      checks.nested.certificate.formation.members.members
    have t := b.nested_rules ids layout setup checks.parents row base checks.interfaces
      checks.contributions counts
    obtain ⟨ls, slots⟩ := b.nested_reuse ids layout setup checks.parents row base checks.recursorNames
      checks.nested.members.spans
    have block : Reuse.Placed b ids (b.nestedBlock ids H r) := ⟨.nested e f ls t, slots⟩
    refine (block.fresh_or_covered layout setup checks.reuse valid placed .nested).imp_right ?_
    intro fresh
    exact ⟨inputs.nested front row base cert rank fresh,
      (retain _ _).mpr ⟨ev.add_nested e, recorded.add_nested f, rules.add ⟨b, t⟩, placed.add ⟨b, block⟩⟩,
      b.earlierConstructors_of_ids layout setup checks.parents checks.nested.identity
        families (ev.paired valid.reaches),
      b.nested_names ids layout setup checks.parents row base checks.recursorNames linked⟩

theorem install_of_packages (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (backed : Backing key params log b.events)
    (named : EndToEnd.Pins.Named params ids)
    (linked : EndToEnd.Recursors.Linked log ids)
    (retain : Retains key params ids log)
    (shared : b.Conditions ids) (inputs : b.PackageInputs ids) : b.Install ids :=
  install_of_steps (b.step_of_packages ids layout setup checks backed named linked retain shared inputs)

end VLean.K.History.Batch
