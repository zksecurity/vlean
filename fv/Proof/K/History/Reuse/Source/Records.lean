import Proof.K.History.Installation

/-! The blocks that a batch declares, with the rank of each block, and the slot
records of their constants. Every constant has a record at the rank of the
block. The theorems use only the rows and the static checks of the key. The
block need not be in the history, and none of its judgments is assumed. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Core.Families Expressions
open Core.Families.Nested (PublicBlock)
open Nested (Header.Row Header.Recovers Publication.Entry)

variable {key : OracleCircuit} {params : Array F} {log : Log}

/-- A block that the rows of a batch declare, at the last rank of its span. -/
inductive DeclaredBlock (b : Batch key params log) (ids : Assignment) : F → PublicBlock → Prop
  | direct (s : Direct.Decoded b ids) : DeclaredBlock b ids s.last ⟨s.block, []⟩
  | staged {j : Nat} {r : Frame} {es : List Family.Seal.Entry}
      (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
      (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
      DeclaredBlock b ids (cell r.cur 90) ⟨b.familyBlock ids r es, []⟩
  | nested {j : Nat} {r : Frame} {H : Nested.Header.Tables}
      (row : Header.Row key params b.w.publicValues b.w.traces b.events Nested.Header.hdr j r)
      (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H) :
      DeclaredBlock b ids (cell r.cur 167) (b.nestedBlock ids H r)

/-- A slot record at the rank `n` whose slot has the index `x`. -/
def RecordAt (b : Batch key params log) (ids : Assignment) (n : F) (x : Nat) : Prop :=
  ∃ (i kind u ty v hv ax : F) (tail : List F),
    ((7, i :: kind :: u :: ty :: v :: hv :: ax :: n :: tail), (1 : F)) ∈ b.events ∧
    (b.localReader ids).slot i = x

variable {b : Batch key params log} {ids : Assignment}

/-- The records of the constants of a block of AIR 213 or 214. -/
theorem direct_records (checks : Direct.Checks key) (s : Direct.Decoded b ids) :
    ∀ e ∈ s.block.entries, RecordAt b ids s.last e.constant.index := by
  have raw : ∀ e ∈ s.raw.entries, RecordAt b ids s.last e.constant.index := by
    cases s with
    | empty y own =>
      have slots := Family.Empty.slots_of_active (Direct.Decoded.active checks y own)
      intro e mem
      change e ∈ (b.emptyBlock ids _ y.frame).entries at mem
      rw [Batch.emptyBlock, Family.Empty.entries_eq] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · have own : RecordAt b ids (cell y.frame.cur 15) ((b.localReader ids).slot (cell y.frame.cur 8)) :=
          ⟨_, _, _, _, _, _, _, _, slots.former, rfl⟩
        rwa [slots.formerRank] at own
      · have own : RecordAt b ids (cell y.frame.cur 42) ((b.localReader ids).slot (cell y.frame.cur 35)) :=
          ⟨_, _, _, _, _, _, _, _, slots.recursor, rfl⟩
        rwa [slots.recursorRank] at own
    | direct x =>
      have record {id kind nu ty hasValue : F} {name : List F}
          (slot : Family.Constructors.SlotAt b.events id kind nu ty hasValue
            (Direct.Decoded.direct x).last name) :
          RecordAt b ids (Direct.Decoded.direct x).last ((b.localReader ids).slot id) := by
        obtain ⟨_, _, _, _, sent⟩ := slot
        exact ⟨_, _, _, _, _, _, _, _, sent, rfl⟩
      intro e mem
      change e ∈ (x.block _).entries at mem
      rw [Family.DirectBatch.DirectBlock.block, Family.Constructors.entries_eq] at mem
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | ⟨⟨c, j⟩, inside, rfl⟩ | rfl
      · exact record x.decoded.header.former
      · obtain ⟨y, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx inside)
        obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp listed
        exact record (x.decoded.whole.good i y found).slot
      · obtain ⟨_, slot, _⟩ := x.decoded.header.recursor
        exact record slot
  intro e mem
  rw [Direct.Decoded.block, Direct.entries_named] at mem
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
  exact raw e inside

section Rows
variable (layout : Layout key) (setup : Setup params log)
include layout setup

/-- The records of the constants of the block of a seal. -/
theorem staged_records (checks : EvidenceChecks key) {r : Frame} {es : List Family.Seal.Entry}
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    ∀ e ∈ (b.familyBlock ids r es).entries, RecordAt b ids (cell r.cur 90) e.constant.index := by
  obtain ⟨_, replay⟩ := setup.replay
  have injective := b.local_injective ids layout setup checks.ids
    (b.familyIds layout setup checks.ids.names checks.members)
  have support := Family.Assembly.support_of_batch checks.assembly b.evaluated replay injective
  intro e mem
  obtain ⟨_, _, _, _, _, _, sent, index, _⟩ := Family.Decoded.stored support sealed mem
  exact ⟨_, _, _, _, _, _, _, _, sent, index.symm⟩

/-- The records of the constants of a nested block, with its auxiliary recursors. -/
theorem nested_records (publication : Nested.Publication.checkInventory key = true)
    {j : Nat} {r : Frame} {H : Nested.Header.Tables}
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Nested.Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H) :
    ∀ c ∈ (b.nestedBlock ids H r).constants, RecordAt b ids (cell r.cur 167) c.index := by
  have record {role i n kind id arity type : F}
      (entry : Publication.Entry r H role i n kind id arity type) :
      RecordAt b ids (cell r.cur 167) ((b.localReader ids).slot id) := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, sent⟩, _⟩ :=
      (b.nested_published ids layout setup row base publication entry).entry
    exact ⟨_, _, _, _, _, _, _, _, sent, rfl⟩
  intro c mem
  cases mem_constants.mp mem with
  | former at_ =>
    obtain ⟨_, _, memAt, _, _, rfl⟩ := b.nested_member ids base at_
    exact record (.former (i := ofNat _) memAt)
  | @ctor i n _ _ at_ sub =>
    obtain ⟨_, _, memAt, _, _, rfl⟩ := b.nested_member ids base at_
    simp only [Nested.Header.memberOf, List.getElem?_zipWith_eq_some] at sub
    obtain ⟨_, _, ctorAt, _, rfl⟩ := sub
    obtain ⟨count, size, _⟩ := (base.members memAt).row
    have index : (ofNat n).val = n :=
      Nested.Header.val_ofNat (i := count) (by rw [size]; exact (List.getElem?_eq_some_iff.mp ctorAt).1)
    exact record (.ctor (n := ofNat n) memAt (by rwa [index]))
  | recursor at_ =>
    obtain ⟨_, _, _, recAt, _, rfl⟩ := b.nested_member ids base at_
    exact record (.recursor recAt)
  | auxiliary at_ =>
    have inside := List.mem_of_getElem? at_
    simp only [Batch.nestedBlock, Nested.Header.Tables.publicBlock, List.mem_map] at inside
    obtain ⟨x, inside, rfl⟩ := inside
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    have index : (ofNat i).val = i :=
      Nested.Header.val_ofNat (i := cell r.cur 124) (by
        rw [← base.recs_length]
        exact (List.getElem?_eq_some_iff.mp recAt).1)
    exact record (.recursor (i := ofNat i) (x := x) (by rwa [index]))

/-- **The rank of a declared block.** Every constant of the block has a slot
record of the batch at the rank of the block. -/
theorem DeclaredBlock.rank (checks : Batch.PackageChecks key) {n : F} {p : PublicBlock}
    (declared : DeclaredBlock b ids n p) : ∀ c ∈ p.constants,
    ∃ (i kind u ty v hv ax : F) (tail : List F),
      ((7, i :: kind :: u :: ty :: v :: hv :: ax :: n :: tail), (1 : F)) ∈ b.events ∧
      (b.localReader ids).slot i = c.index := by
  have ordinary {B : Core.Families.Block} {n : F}
      (records : ∀ e ∈ B.entries, RecordAt b ids n e.constant.index) :
      ∀ c ∈ (⟨B, []⟩ : PublicBlock).constants, RecordAt b ids n c.index := by
    intro c mem
    simp only [PublicBlock.constants, List.map_nil, List.append_nil, List.mem_map] at mem
    obtain ⟨e, inside, rfl⟩ := mem
    exact records e inside
  cases declared with
  | direct s => exact ordinary (direct_records checks.direct s)
  | staged _ sealed => exact ordinary (staged_records layout setup checks.evidence sealed)
  | nested row base => exact nested_records layout setup checks.nested.publication row base

end Rows
end VLean.K.History.Reuse

#print axioms VLean.K.History.Reuse.direct_records
#print axioms VLean.K.History.Reuse.staged_records
#print axioms VLean.K.History.Reuse.nested_records
#print axioms VLean.K.History.Reuse.DeclaredBlock.rank
