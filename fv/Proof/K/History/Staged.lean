import Proof.K.History.Stage.Replay
import Proof.K.History.RankReads
import Proof.K.History.Reuse.Declared
import Proof.K.History.Backing
import Proof.K.Family.Step
import Proof.K.Family.Annotations

/-! Enter an ordinary block at the last rank of the seal. A later
request for any of the same entries can reuse this admission. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core Core.Admission Core.Families
open Family

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {j : Nat} {es : List Seal.Entry}
  {ds : List Declaration} {Γ : Context} {n : Nat}

structure StagedChecks (key : OracleCircuit) : Prop where
  assembly : Assembly.Checks key
  ids : IdentityChecks key
  levels : LevelExports.checkAll key = true
  names : Location.checkNames key = true

/-- The history and judgments needed to install a new staged block. -/
structure StagedFacts (ids : Assignment) (ds : List Declaration) (Γ : Context)
    (r : Frame) (es : List Seal.Entry) : Prop where
  fresh : ∀ e ∈ (b.familyBlock ids r es).entries, Fresh Γ e.constant.index
  authentic : ∀ e ∈ (b.familyBlock ids r es).entries,
    e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical ds) (b.familyBlock ids r es) = true
  staged : let B := b.familyBlock ids r es
    let roles := Reserved.roles (canonical ds)
    Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns (Stage.base Γ ids params log (b.counts ids)) B roles) B r

structure StagedInputs (ids : Assignment) (ds : List Declaration) (Γ : Context)
    (r : Frame) (es : List Seal.Entry) : Prop extends StagedFacts b ids ds Γ r es where
  keep : let B := b.familyBlock ids r es
    ids.keep (.family B :: ds) (published (Reserved.roles (canonical ds)) Γ B)
  suffix : ∀ m ∈ (b.familyBlock ids r es).members, m.recursor.name = .str m.former.name "rec"

theorem staged_admitted (layout : Layout key) (setup : Setup params log)
    (checks : StagedChecks key) (backed : Backing key params log b.events)
    (named : EndToEnd.Pins.Named params ids) (families : b.FamilyIds)
    (ok : Admitted ids log ds Γ)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (inputs : b.StagedInputs ids ds Γ r es) :
    let B := b.familyBlock ids r es
    Admitted ids log (.family B :: ds) (published (Reserved.roles (canonical ds)) Γ B) := by
  intro B
  obtain ⟨_, replay⟩ := setup.replay
  refine ⟨.family ok.reaches inputs.fresh (ok.family_newNames (b.family_labels ids) inputs.fresh)
    inputs.authentic ?_, b.family_recorded ids layout setup sealed.rows ok, inputs.keep⟩
  apply b.family_step ids layout setup named ok sealed.rows
  apply Stage.replay ok.reaches (arity := b.counts ids) (ids := ids) (params := params) (log := log)
    (after := published (Reserved.roles (canonical ds)) (Stage.base Γ ids params log (b.counts ids)) B)
  exact Assembly.family_step checks.assembly layout.points.slots b.evaluated replay b.logged setup.good
    (backed.levels layout setup checks.levels) (fun _ h => h)
    (b.local_injective ids layout setup checks.ids families) row sealed
    (Assembly.annotated_of_pinned b ids setup _) (b.family_indices ids layout setup sealed.rows)
    (b.family_names ids layout setup sealed.rows) inputs.suffix inputs.staged

/-- Locate a seal for the requested entry. Its rank is bounded even when
the only use is a final export. The first disjunct handles siblings and
repeated requests for a previously installed block. -/
theorem staged_package (layout : Layout key) (setup : Setup params log)
    (checks : StagedChecks key) (backed : Backing key params log b.events)
    (named : EndToEnd.Pins.Named params ids) (families : b.FamilyIds)
    (ok : Admitted ids log ds Γ) (x : Package b) (air : x.route.air = 212) (need : x.Needed n)
    (install : ∀ {i r es},
      Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group i r →
      Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es →
      (cell r.cur 90).val ≤ n →
      Reuse.Covered ds (.family (b.familyBlock ids r es)) ∨ b.StagedInputs ids ds Γ r es) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later := by
  have inv : LocationChecks key := ⟨checks.assembly.seal_, checks.names⟩
  obtain ⟨i, r, row, rank, declared⟩ := b.declared_of_package ids layout setup inv x air
  obtain ⟨es, sealed⟩ := b.family_block ids layout setup inv row
  rcases install row sealed (rank need) with old | inputs
  · exact ⟨ds, Γ, List.suffix_refl _, ok, old (declared sealed (List.mem_singleton_self _))⟩
  · have step := b.staged_admitted ids layout setup checks backed named families ok row sealed inputs
    exact ⟨_, _, List.suffix_cons _ _, step, declared sealed List.mem_cons_self⟩

end VLean.K.History.Batch
