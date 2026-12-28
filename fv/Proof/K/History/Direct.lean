import Proof.K.Family.Annotations.Pinned
import Proof.K.History.Stage.Replay
import Proof.K.History.RankReads
import Proof.K.History.Reuse.Declared
import Proof.K.History.Direct.Block

/-! The step of `Batch.StepAt` for the exports of AIR 213 and AIR 214. The
block of an export is admitted at the last rank of its span, by the empty rule
or by one of the direct rules, in a positive sort or in `Prop`. A row that asks
for a block already in the history is served by the same block. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Core Core.Families Core.Admission
open Family.DirectBatch (pinned fieldReads)

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment} {ds : List Declaration} {Γ : Context} {n limit : Nat}

namespace Decoded

/-- The staged judgments of the block, about its named entries. The empty rule
checks the type of its recursor before the last rank. The direct rules use the
judgments below the first rank before the types of the block are added, and
those below the last rank after. -/
def Staged (s : Decoded b ids) (roles : Roles) (Γ : Context) : Prop :=
  match s with
  | .empty y _ => Family.Empty.ReadsFormation key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      (withTypes (withColumns Γ s.block roles) s.block roles s.block.entries) y.frame
  | .direct _ =>
      Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
        (withColumns Γ s.block roles) s.first.val ∧
      Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
        (withTypes (withColumns Γ s.block roles) s.block roles s.block.entries) s.last.val

/-- Both rules follow from the judgments below the two ranks of the span. -/
theorem Staged.of_below {s : Decoded b ids} {roles : Roles}
    (early : Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (withColumns Γ s.block roles) s.first.val)
    (below : Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (withTypes (withColumns Γ s.block roles) s.block roles s.block.entries) s.last.val) :
    s.Staged roles Γ := by
  cases s with
  | empty y own => exact Family.Empty.ReadsFormation.of_below below
  | direct x => exact ⟨early, below⟩

end Decoded

/-- The history and judgments needed to install a new direct block. -/
structure Facts (ids : Assignment) (ds : List Declaration) (Γ : Context) (s : Decoded b ids) : Prop where
  fresh : ∀ e ∈ s.block.entries, Fresh Γ e.constant.index
  authentic : ∀ e ∈ s.block.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical ds) s.block = true
  staged : s.Staged (Reserved.roles (canonical ds)) (Stage.base Γ ids params log (b.counts ids))

structure Inputs (ids : Assignment) (ds : List Declaration) (Γ : Context) (s : Decoded b ids) : Prop extends Facts ids ds Γ s where
  keep : ids.keep (.family s.block :: ds) (published (Reserved.roles (canonical ds)) Γ s.block)
  suffix : ∀ m ∈ s.block.members, m.recursor.name = .str m.former.name "rec"

section Step
variable (layout : Layout key) (setup : Setup params log) (checks : Checks key)
  (backed : Batch.Backing key params log b.events) (named : EndToEnd.Pins.Named params ids) (families : b.FamilyIds)
include layout setup checks backed named families

omit named in
/-- The block rule before interpreting annotation addresses in a particular
history. The staging context may restrict its implicit observations. -/
theorem Decoded.pinnedStep (s : Decoded b ids)
    (suffix : ∀ m ∈ s.block.members, m.recursor.name = .str m.former.name "rec")
    {roles : Roles} {temp : Context} (staged : s.Staged roles temp) :
    FamilyStep roles (pinned params ids.slot) temp s.block (published roles temp s.block) := by
  have indices := s.indices layout setup checks families
  have names := s.names layout setup checks families
  have types := s.types layout setup checks
  cases s with
  | empty y own =>
    have member := y.active.empty_member (Γ := temp) (name := fun _ => .anonymous) (slot := ids.slot)
      (roles := namedRoles ids.name roles) checks.empty b.evaluated y.member own (by
        intro d
        have read := staged
        simp only [Decoded.Staged, Decoded.block, staged_named, columns_named] at read
        exact read)
    have member := empty_named member
    rw [← columns_named] at member
    exact .empty _ member indices names (suffix _ (List.mem_cons_self ..)) types
  | direct x =>
    obtain ⟨early, below⟩ := staged
    simp only [Decoded.block, staged_named, columns_named] at early below
    have member := x.decoded.direct checks.direct.constructors b.evaluated (b.store ids layout setup)
        (fieldReads b ids layout setup checks.direct families (b.importedLeq backed layout setup checks.levels))
        (nameOf := fun _ => .anonymous) early below
    rcases member with ⟨_, family⟩ | ⟨_, family⟩
    · have family := direct_named family
      rw [← columns_named] at family
      exact .direct _ family indices names (suffix _ (List.mem_cons_self ..)) types
    · have family := recursive_named family
      rw [← columns_named] at family
      exact .directRecursive _ family indices names (suffix _ (List.mem_cons_self ..)) types

/-- **The family step** of the empty rule and of the four direct rules, for the
roles under which the judgments were staged. The annotations are those of the
admitted history. -/
theorem Decoded.familyStep (s : Decoded b ids) (ok : Admitted ids log ds Γ)
    (suffix : ∀ m ∈ s.block.members, m.recursor.name = .str m.former.name "rec")
    {roles : Roles} (staged : s.Staged roles (Stage.base Γ ids params log (b.counts ids))) :
    FamilyStep roles (Reserved.annotations (canonical ds)) Γ s.block (published roles Γ s.block) := by
  apply Family.Annotations.step_of_pinned named setup ok (s.bound layout setup checks)
  let temp := Stage.base Γ ids params log (b.counts ids)
  apply Stage.replay ok.reaches (arity := b.counts ids) (ids := ids) (params := params) (log := log)
    (after := published roles temp s.block)
  exact s.pinnedStep layout setup checks backed families suffix staged

/-- **Admission.** The block of the rows extends the history. -/
theorem direct_admitted (s : Decoded b ids) (ok : Admitted ids log ds Γ) (inputs : Inputs ids ds Γ s) :
    Admitted ids log (.family s.block :: ds) (published (Reserved.roles (canonical ds)) Γ s.block) :=
  ⟨.family ok.reaches inputs.fresh (ok.family_newNames s.labels inputs.fresh) inputs.authentic
      (s.familyStep layout setup checks backed named families ok inputs.suffix inputs.staged),
    s.recorded layout setup checks ok, inputs.keep⟩

/-- **The step.** Every export of AIR 213 or 214 needed at rank `n` has a
block whose last rank is at most `n`. When this block is in the history, or
its premises hold, some extension of the history declares the export. -/
theorem direct_package (ok : Admitted ids log ds Γ) (x : Batch.Package b)
    (air : x.route.air = 213 ∨ x.route.air = 214) (need : x.Needed n) (within : n ≤ limit)
    (install : ∀ s : Decoded b ids, Serves x s → s.last.val ≤ n → s.last.val ≤ limit →
      Reuse.Covered ds (.family s.block) ∨ Inputs ids ds Γ s) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later := by
  obtain ⟨s, serves⟩ := block_of_package layout setup checks families ids x air
  rcases install s serves (serves.rank need) ((serves.rank need).trans within) with old | inputs
  · exact ⟨ds, Γ, List.suffix_refl _, ok, old (serves.seen need (List.mem_singleton_self _))⟩
  · exact ⟨_, _, List.suffix_cons _ _, direct_admitted layout setup checks backed named families s ok inputs,
      serves.seen need (List.mem_cons_self ..)⟩

end Step
end VLean.K.History.Direct
