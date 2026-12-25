import Proof.K.History.Stage.Family
import Proof.K.History.Stage.DirectTypes
import Proof.K.History.Stage.SealTypes

/-! Discharge the staged judgments of both ordinary routes. The only
condition on a fresh family's semantics is the reserved-name check. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission Core.Families

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {limit n : Nat}
  (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
  (checks : PackageChecks key) (retain : Retains key params ids log)
  (named : EndToEnd.Pins.Named params ids) (backed : Backing key params log b.events)

def Authentic (ds : List Declaration) (B : Core.Families.Block) : Prop :=
  ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical ds) B = true

include layout setup checks retain named backed

/-- The staged judgments of a sealed block, under the roles of any reserved
history that matches the block. The rows observe only the implicit addresses
that `allow` retains, among them every slot of the block. -/
theorem staged_judgments_masked {allow : Nat → Bool}
    (providers : Stage.SealTypes.checkInventory key = true)
    (front : b.Prefix ids ds Γ limit n) {i r es}
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (finish : (cell r.cur 90).val ≤ n)
    (fresh : ∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ (b.familyBlock ids r es).entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h (b.familyBlock ids r es) = true)
    (eligible : Judgment.Eligible params b.events (b.localReader ids) allow (cell r.cur 90).val)
    (own : ∀ e ∈ (b.familyBlock ids r es).entries, allow e.constant.index = true)
    (imports : ∀ {Ω}, Agrees Γ Ω → ImportsBacked log (Judgment.EntryMeaning
      (Judgment.masked Ω allow) (Judgment.references log ids.slot) log) b.events) :
    let B := b.familyBlock ids r es
    let roles := Reserved.roles h
    Family.Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns (Judgment.masked (Stage.base Γ ids params log (b.counts ids)) allow)
        B roles) B r := by
  have bounds := sealed.seal_
  have stages := masked_stages_of_span layout setup checks retain named backed front bounds.span
    (bounds.first_le.trans bounds.ready_lt.le) bounds.rank_bound finish fresh
    (b.family_indices ids layout setup sealed.rows) (b.family_bound ids layout setup sealed.rows)
    (Reuse.staged_slots layout setup checks.evidence row sealed) (b.family_labels ids) auth
    eligible own imports
  refine stages.seal bounds.ready_lt ?_ ?_
  · intro Δ old new
    exact b.formers_available ids layout setup checks providers row sealed front.valid front.past
      finish (old _ _ _ _) new
  · intro Δ old new
    exact b.entries_available ids layout setup checks providers row sealed front.valid front.past
      finish (old _ _ _ _) new

/-- The staged judgments of a sealed block, under the roles of any reserved
history that matches the block. -/
theorem staged_judgments (providers : Stage.SealTypes.checkInventory key = true)
    (front : b.Prefix ids ds Γ limit n) {i r es}
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (finish : (cell r.cur 90).val ≤ n)
    (fresh : ∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ (b.familyBlock ids r es).entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h (b.familyBlock ids r es) = true) :
    let B := b.familyBlock ids r es
    let roles := Reserved.roles h
    Family.Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns (Stage.base Γ ids params log (b.counts ids)) B roles) B r := by
  rw [← Stage.masked_all (Stage.base Γ ids params log (b.counts ids))]
  exact b.staged_judgments_masked layout setup checks retain named backed providers front row sealed finish
    fresh auth (.all _ _ _ _) (fun _ _ => rfl) (front.imports (List.suffix_refl _) front.valid)

/-- The staged judgments of a direct block, under the roles of any reserved
history that matches the block. The rows observe only the implicit addresses
that `allow` retains, among them every slot of the block. -/
theorem direct_judgments_masked {allow : Nat → Bool} (front : b.Prefix ids ds Γ limit n)
    (s : Direct.Decoded b ids) (finish : s.last.val ≤ n)
    (fresh : ∀ e ∈ s.block.entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ s.block.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h s.block = true)
    (eligible : Judgment.Eligible params b.events (b.localReader ids) allow s.last.val)
    (own : ∀ e ∈ s.block.entries, allow e.constant.index = true)
    (imports : ∀ {Ω}, Agrees Γ Ω → ImportsBacked log (Judgment.EntryMeaning
      (Judgment.masked Ω allow) (Judgment.references log ids.slot) log) b.events) :
    s.Staged (Reserved.roles h) (Judgment.masked (Stage.base Γ ids params log (b.counts ids)) allow) := by
  obtain ⟨_, span⟩ := Stage.direct_span b checks s
  have bounds := s.ranks layout checks.direct
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have stages := masked_stages_of_span layout setup checks retain named backed front span bounds.2.1.le
    bounds.2.2 finish fresh (s.indices layout setup checks.direct families)
    (s.bound layout setup checks.direct) (Reuse.direct_slots layout checks.directEvidence s)
    s.labels auth eligible own imports
  refine stages.singleton ?_
  intro Δ old new
  exact Stage.direct_local_types b layout setup checks s front.valid front.past finish old new

/-- The staged judgments of a direct block, under the roles of any reserved
history that matches the block. -/
theorem direct_judgments (front : b.Prefix ids ds Γ limit n)
    (s : Direct.Decoded b ids) (finish : s.last.val ≤ n)
    (fresh : ∀ e ∈ s.block.entries, Fresh Γ e.constant.index)
    {h : Reserved.History}
    (auth : ∀ e ∈ s.block.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h s.block = true) :
    s.Staged (Reserved.roles h) (Stage.base Γ ids params log (b.counts ids)) := by
  rw [← Stage.masked_all (Stage.base Γ ids params log (b.counts ids))]
  exact b.direct_judgments_masked layout setup checks retain named backed front s finish fresh auth
    (.all _ _ _ _) (fun _ _ => rfl) (front.imports (List.suffix_refl _) front.valid)

theorem staged_facts (providers : Stage.SealTypes.checkInventory key = true)
    (front : b.Prefix ids ds Γ limit n) {i r es}
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (finish : (cell r.cur 90).val ≤ n)
    (fresh : ∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index)
    (auth : Authentic ds (b.familyBlock ids r es)) :
    b.StagedFacts ids ds Γ r es :=
  ⟨fresh, auth, b.staged_judgments layout setup checks retain named backed providers front row
    sealed finish fresh auth⟩

theorem direct_facts (front : b.Prefix ids ds Γ limit n)
    (s : Direct.Decoded b ids) (finish : s.last.val ≤ n)
    (fresh : ∀ e ∈ s.block.entries, Fresh Γ e.constant.index)
    (auth : Authentic ds s.block) : Direct.Facts ids ds Γ s :=
  ⟨fresh, auth, b.direct_judgments layout setup checks retain named backed front s finish fresh auth⟩

end VLean.K.History.Batch
