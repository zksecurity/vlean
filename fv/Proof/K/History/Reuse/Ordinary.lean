import Proof.K.History.Reuse.Block
import Proof.K.History.Evidence.Staged
import Proof.K.History.Evidence.Direct

/-! The coordinates and the local slots of a block without auxiliaries, from
the rows that decode it. The first part is for the block of a seal of AIR 212,
the second for the blocks of AIR 213 and AIR 214: the empty rule, and the
direct rules in a positive sort and in `Prop`.

The slot record of each entry has the last rank of the block's span. This rank
is positive, so the record is not one of an import. Nothing here assumes that
the block is in the history. -/

set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Core.Families Expressions
open EndToEnd.Recursors (Link)

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment}

/-- Two linked digests at the indices of each member give the coordinates of
the block. -/
theorem Links.of_slots {B : Core.Families.Block}
    (linked : ∀ m ∈ B.members, ∃ p c : Digest,
      ids.slot p = m.former.index ∧ ids.slot c = m.recursor.index ∧ Link log p c 0) :
    Links ids log ⟨B, []⟩ where
  original := by
    intro m mem
    obtain ⟨p, c, former, recursor, link⟩ := linked m mem
    rw [← former, ← recursor, ids.address_slot, ids.address_slot]
    exact link
  auxiliary := by
    intro i a at_
    cases at_

/-- Without auxiliaries only the entries need slot records. -/
theorem Slots.of_entries {B : Core.Families.Block}
    (entries : ∀ e ∈ B.entries, Stored b ids e.constant.index e.universes e.constant.type) :
    Slots b ids ⟨B, []⟩ := ⟨entries, fun _ mem => nomatch mem⟩

/-! ### The block of a seal -/

section Staged
variable (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
  {r : Frame} {j : Nat} {es : List Family.Seal.Entry}
include layout setup checks

theorem staged_links
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    Links ids log ⟨b.familyBlock ids r es, []⟩ :=
  .of_slots (b.staged_links ids layout setup checks.root sealed)

/-- The records are at the rank of the seal, which ends a staged span. -/
theorem staged_slots
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    Slots b ids ⟨b.familyBlock ids r es, []⟩ := by
  obtain ⟨_, replay⟩ := setup.replay
  have injective := b.local_injective ids layout setup checks.ids
    (b.familyIds layout setup checks.ids.names checks.members)
  have support := Family.Assembly.support_of_batch checks.assembly b.evaluated replay injective
  have staged : cell r.cur 90 ≠ 0 := by
    intro zero
    have less := (Spans.staged_bounds b.evaluated (Family.Seal.spans_check checks.members.sealed)
      (row.active.request (bus := 59) (message := [.lit 1, .cur 19, .cur 26, .cur 90]) (by decide))).2.1
    rw [show total params r (.cur 90) = 0 from zero] at less
    exact absurd less (Nat.not_lt_zero _)
  refine .of_entries fun x mem => ?_
  obtain ⟨s, u, ty, v, ax, tail, sent, index, count, type⟩ := Family.Decoded.stored support sealed mem
  refine ⟨s, _, u, ty, v, 0, ax, _, tail, ?_, staged, sent, index.symm, count.symm, type.symm⟩
  cases x.position <;> simp [Family.Decoded.kindTag]

/-- **The block of a seal.** It has the evidence for reuse under the
assumptions of `Batch.staged_evidence`. -/
theorem staged_reuse
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    Links ids log ⟨b.familyBlock ids r es, []⟩ ∧ Slots b ids ⟨b.familyBlock ids r es, []⟩ :=
  ⟨staged_links layout setup checks sealed, staged_slots layout setup checks row sealed⟩

end Staged

/-! ### The blocks of the empty and the direct rules -/

/-- The records of a block do not depend on its names. -/
theorem Slots.named {B : Core.Families.Block} {f : Nat → ConLeche.Name}
    (entries : ∀ e ∈ B.entries, Stored b ids e.constant.index e.universes e.constant.type) :
    Slots b ids ⟨Direct.nameBlock f B, []⟩ := by
  refine .of_entries ?_
  rw [Direct.entries_named]
  intro e mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  exact entries x inside

section Direct
open Direct (Decoded)
variable (layout : Layout key) (setup : Setup params log) (checks : Direct.EvidenceChecks key)
  (s : Decoded b ids)
include layout checks

/-- The last rank of the span is positive. -/
theorem direct_rank : s.last ≠ 0 := by
  intro zero
  have less := (s.ranks layout checks.rules).2.1
  rw [zero] at less
  exact absurd less (Nat.not_lt_zero _)

/-- The records are at the last rank of the block. -/
theorem direct_slots : Slots b ids ⟨s.block, []⟩ := by
  have staged := direct_rank layout checks s
  cases s with
  | empty y own =>
    have active := Decoded.active checks.rules y own
    have slots := Family.Empty.slots_of_active active
    refine Slots.named (B := b.emptyBlock ids (fun _ => .anonymous) y.frame) ?_
    intro e mem
    rw [Batch.emptyBlock, Family.Empty.entries_eq] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨_, _, _, _, _, _, _, _, _, ?_, ?_, slots.former, rfl, rfl, rfl⟩
      · rw [slots.formerKind]
        decide
      · exact slots.formerRank ▸ staged
    · have store : Judgment.Application.Store key params b.w.publicValues _ b.w.traces b.events
          (b.localReader ids) :=
        ⟨b.evaluated, checks.rules.empty.expressions, checks.rules.empty.arrays,
          Arrays.agrees b.evaluated checks.rules.empty.levels checks.rules.empty.arrays (b.localReader ids)⟩
      have small := (Family.Empty.major_read (name := fun _ => .anonymous) b.evaluated store rfl
        checks.rules.empty.levels checks.rules.empty.levelParams active).2
      refine ⟨_, _, _, _, _, _, _, _, _, ?_, ?_, slots.recursor, rfl, ?_, rfl⟩
      · rw [slots.recursorKind]
        decide
      · exact slots.recursorRank ▸ staged
      · exact (congrArg Fin.val slots.arity).trans (Family.Constructors.succ_val small)
  | direct x =>
    have record {id kind nu ty hasValue : F} {name : List F}
        (slot : Family.Constructors.SlotAt b.events id kind nu ty hasValue (Decoded.direct x).last name)
        (member : kind ∈ ([4, 5, 6] : List F)) :
        Stored b ids ((b.localReader ids).slot id) nu.val (readExpr (b.localReader ids) b.w.traces ty) := by
      obtain ⟨_, _, _, _, sent⟩ := slot
      exact ⟨_, _, _, _, _, _, _, _, _, member, staged, sent, rfl, rfl, rfl⟩
    refine Slots.named (B := x.block fun _ => .anonymous) ?_
    intro e mem
    rw [Family.DirectBatch.DirectBlock.block, Family.Constructors.entries_eq] at mem
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | ⟨⟨c, j⟩, inside, rfl⟩ | rfl
    · exact record x.decoded.header.former (by decide)
    · obtain ⟨y, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx inside)
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp listed
      exact record (x.decoded.whole.good i y found).slot (by decide)
    · obtain ⟨nuR, slot, value⟩ := x.decoded.header.recursor
      have own := record slot (by decide)
      rw [value] at own
      exact own

include setup

theorem direct_links : Links ids log ⟨s.block, []⟩ :=
  .of_slots (EndToEnd.Recursors.Direct.links layout setup checks.rules checks.headers s)

/-- **A decoded block of AIR 213 or 214.** It has the evidence for reuse under
the assumptions of `Direct.Decoded.evidence`. -/
theorem direct_reuse : Links ids log ⟨s.block, []⟩ ∧ Slots b ids ⟨s.block, []⟩ :=
  ⟨direct_links layout setup checks s, direct_slots layout checks s⟩

end Direct
end VLean.K.History.Reuse

#print axioms VLean.K.History.Reuse.staged_links
#print axioms VLean.K.History.Reuse.staged_slots
#print axioms VLean.K.History.Reuse.staged_reuse
#print axioms VLean.K.History.Reuse.direct_links
#print axioms VLean.K.History.Reuse.direct_slots
#print axioms VLean.K.History.Reuse.direct_reuse
