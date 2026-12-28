import Proof.K.History.Evidence.Nested
import Proof.K.History.Evidence.Fields
import Proof.K.History.Evidence.NestedFields.Rows
import Proof.K.History.Evidence.NestedFields.Flag
import Proof.K.Family.RecFields

/-! The interface records of a nested block that a batch checks.

Each inductive type and each constructor of the block has a row of AIR 242
that declares it, and each recursor has one too. The interface at the address
of the entry has the counts that this row provides, whether or not the row
sends an IndData, CtorData or RecData message with a nonzero multiplicity.
These counts are the ones in the header tables, and so those of the block.

The recursion flag of the block is a Boolean, and its column in the header row
has no constraint there. The scan behind the certificate of the block makes it
a bit, so `nested_fields` needs the static checks of the certificate rows and
of the scan. `nested_former_column` states the record of an inductive type
with the column itself and does not need them. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions Core.Families Core.Families.Nested
open Nested Nested.Formation
open Family.Parent (ParentChecks)
open Family.DataFields (Describes)
open Family.RecData (Provider)
open Header (MemData RecData CtorData ofNat_val val_ofNat)
open NestedFields

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

section Header
variable (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include layout setup

private theorem nested_store : Judgment.Application.Store key params b.w.publicValues b.w.heights
    b.w.traces b.events (b.localReader ids) :=
  ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩

/-- A declaration row of AIR 242 describes the entry of its slot. -/
private theorem describes_of_row (interfaces : Slot.FamilyIds.Checks key) {s : Family.DataFields.Source}
    (listed : s ∈ Family.DataFields.locals) (air : s.air = 242) {m : LevelNorm.Member} (gate : m.selector = s.gate)
    {i : Nat} {ra : Frame} (own : Header.Row key params b.w.publicValues b.w.traces b.events m i ra) {id : F}
    (slot : cell ra.cur s.slot = id) :
    Describes log (ids.address ((b.localReader ids).slot id)) s.bus (s.values.map (total params ra)) := by
  obtain ⟨a, place⟩ := own.place
  obtain ⟨out, accepted, included⟩ := place.checked b.evaluated.evaluation
  have decoded := (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp decoded).2
  have airId : a.id = 242 := (HeightLimit.covers_at cover place.1).1
  have found := Family.DataFields.local_describes b layout setup interfaces listed
    (List.mem_of_getElem? place.1) (airId.trans air.symm) accepted included (gate ▸ own.active.live)
  rw [show ids.address ((b.localReader ids).slot id) = Address.read b.w.traces id from ids.address_slot _, ← slot]
  exact found

include checks row base

/-- The interface of an inductive type has the counts of its member. Its last
field is the recursion column of the header row. -/
theorem nested_former_column (interfaces : Slot.FamilyIds.Checks key) :
    ∀ m ∈ (b.nestedBlock ids H r).original.members,
      IndAt ids log m.former.index (b.nestedBlock ids H r).original.numParams m.numIndices m.ctors.length
        (cell r.cur 186).val := by
  obtain ⟨_, replay⟩ := setup.replay
  have publication := checks.publication
  have header := Publication.header_checked publication
  intro m mem
  obtain ⟨n, listed⟩ := List.getElem?_of_mem mem
  obtain ⟨x, y, memAt, recAt, index, rfl⟩ := b.nested_member ids base listed
  rw [index] at memAt recAt
  have below := (List.getElem?_eq_some_iff.mp memAt).1
  obtain ⟨i, ra, own, block, first, position⟩ := member_placed b.evaluated publication row base below
  have live := own.active
  have slot := (Publication.original_former b.evaluated publication b.logged replay row base
    layout.judgments.arrays layout.judgments.get live block first).slot_eq
      (.former (x := x) (by rw [position]; exact memAt))
  have scalar := Header.header_read b.evaluated header row (live.request (bus := 222)
    (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148, c 154,
      c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))) first
  simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  obtain ⟨_, _, _, _, np, _, _, _, _, _, _, _, _, _, _, _, _, flag, _⟩ := scalar
  have read := live.request (bus := 228)
    (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
    (List.mem_append_left _ (by decide))
  simp only [List.map_cons, List.map_nil, total, block, first] at read
  obtain ⟨y', at', _, indices, _, size, _⟩ := base.rec_read b.evaluated header row read
  rw [position, recAt] at at'
  cases at'
  obtain ⟨x', memAt', same, count⟩ := (Header.rec_facts (b.nested_store ids layout setup) header
    layout.judgments.get (b.store ids layout setup).levels row base recAt).original (base.members_length ▸ below)
  rw [memAt] at memAt'
  cases memAt'
  refine ⟨_, _, _, _, b.describes_of_row ids layout setup interfaces
    (s := ⟨242, 52, 1930, 84, 74, [c 142, c 178, c 181, c 223], c 236, 607⟩) (by simp [Family.DataFields.locals]) rfl rfl own slot,
    congrArg Fin.val np, ?_, ?_, congrArg Fin.val flag⟩
  · exact congrArg Fin.val (indices.symm.trans same)
  · change (cell ra.cur 181).val = (List.zipWith _ x.ctors y.rules).length
    rw [List.length_zipWith, ← count, Nat.min_self, size]

/-- The interface of a constructor has the counts of the constructor. -/
theorem nested_ctor_at (interfaces : Slot.FamilyIds.Checks key) :
    ∀ m ∈ (b.nestedBlock ids H r).original.members, ∀ z ∈ m.ctors,
      CtorAt ids log z.index (b.nestedBlock ids H r).original.numParams z.numFields := by
  obtain ⟨_, replay⟩ := setup.replay
  have publication := checks.publication
  have header := Publication.header_checked publication
  intro m mem z inside
  obtain ⟨t, listed⟩ := List.getElem?_of_mem mem
  obtain ⟨x, y, memAt, recAt, index, rfl⟩ := b.nested_member ids base listed
  rw [index] at memAt recAt
  obtain ⟨n, listed'⟩ := List.getElem?_of_mem inside
  simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at listed'
  obtain ⟨z, u, ctorAt, ruleAt, rfl⟩ := listed'
  have small := base.members_length ▸ (List.getElem?_eq_some_iff.mp memAt).1
  obtain ⟨i, ra, own, block, first, position, ordinal⟩ :=
    ctor_placed b.evaluated publication row base memAt (List.getElem?_eq_some_iff.mp ctorAt).1
  have live := own.active
  have slot := (Publication.original_ctor b.evaluated publication b.logged replay row base live block first).1.slot_eq
    (.ctor (x := x) (y := z) (by rw [position]; exact memAt) (by rw [ordinal]; exact ctorAt))
  have scalar := Header.header_read b.evaluated header row (live.request (bus := 222)
    (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
      c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide))) first
  simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  obtain ⟨_, _, _, _, np, _⟩ := scalar
  have read := live.request (bus := 229) (message := [c 67, c 116, c 128, c 134, c 74, c 152, c 242, c 119])
    (List.mem_append_left _ (by decide))
  simp only [List.map_cons, List.map_nil, total, block, first] at read
  obtain ⟨y', u', recAt', ruleAt', _, fields, _⟩ := base.rule_read b.evaluated header row read
  rw [position, recAt] at recAt'
  cases recAt'
  rw [ordinal, ruleAt] at ruleAt'
  cases ruleAt'
  obtain ⟨x', z', memAt', ctorAt', _, same⟩ :=
    (Header.rule_facts (b.nested_store ids layout setup) header row base recAt ruleAt).original small
  rw [memAt] at memAt'
  cases memAt'
  rw [ctorAt] at ctorAt'
  cases ctorAt'
  exact ⟨_, _, b.describes_of_row ids layout setup interfaces
    (s := ⟨242, 54, 2148, 85, 74, [c 158, c 152], c 258, 620⟩) (by simp [Family.DataFields.locals]) rfl rfl own slot,
    congrArg Fin.val np, congrArg Fin.val (fields.symm.trans same)⟩

/-- The interface of a recursor, original or auxiliary, has the counts of its
record and the prefix of the block. -/
theorem nested_recursor_at (recursors : Family.RecFields.Checks key) :
    ∀ x ∈ (b.nestedBlock ids H r).recursors,
      RecAt ids log x.constant.index (b.nestedBlock ids H r).original.numParams (b.nestedBlock ids H r).recPrefix
        x.numIndices false := by
  have publication := checks.publication
  have header := Publication.header_checked publication
  have store := b.nested_store ids layout setup
  have reader := (b.store ids layout setup).levels
  intro x mem
  rw [Header.publicBlock_recursors ids.name (fun _ => false) store header layout.judgments.get reader row base] at mem
  rw [Header.publicBlock_recPrefix ids.name (fun _ => false) store header layout.judgments.get reader row base]
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨n, recAt⟩ := List.getElem?_of_mem inside
  -- A row with these columns gives the record.
  have finish {p : Provider} (here : p ≠ .imported) (air : p.air = 242) {m : LevelNorm.Member}
      (gate : m.selector = p.gate) {i : Nat} {ra : Frame}
      (own : Header.Row key params b.w.publicValues b.w.traces b.events m i ra)
      (slot : y.slot = cell ra.cur p.slot) (np : total params ra p.numParams = cell r.cur 121)
      (pre : total params ra p.recPrefix = cell r.cur 176) (ni : y.numIndices = total params ra p.numIndices)
      (isK : total params ra p.isK = 0) :
      RecAt ids log ((b.localReader ids).slot y.slot) (cell r.cur 121).val (cell r.cur 176).val y.numIndices.val
        false := by
    obtain ⟨a, place⟩ := own.place
    obtain ⟨⟨info, exposed, fields⟩, sum⟩ := b.declaration_exposed layout setup recursors here
      (air.symm ▸ place) (gate ▸ own.active.live)
    refine ⟨info, ?_, _, _, _, _, _, fields, congrArg Fin.val np, ?_, congrArg Fin.val ni.symm,
      congrArg Fin.val isK⟩
    · rw [show ids.address ((b.localReader ids).slot y.slot) = Address.read b.w.traces y.slot from
        ids.address_slot _, slot]
      exact exposed
    · rw [← sum, pre]
  obtain ⟨i, ra, ⟨own, block, first, position⟩ | ⟨own, block, first, position⟩⟩ :=
    recursor_placed b.evaluated publication row base (List.getElem?_eq_some_iff.mp recAt).1
  · have live := own.active
    have scalar := Header.header_read b.evaluated header row (live.request (bus := 222)
      (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148, c 154,
        c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))) first
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, _, np, _, _, _, _, _, _, _, _, _, pre, _⟩ := scalar
    have read := live.request (bus := 228)
      (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
      (List.mem_append_left _ (by decide))
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨y', at', slot, indices, _⟩ := base.rec_read b.evaluated header row read
    rw [position, recAt] at at'
    cases at'
    exact finish (p := .original) (by decide) rfl rfl own slot np pre indices rfl
  · have live := own.active
    have scalar := Header.header_read b.evaluated header row (live.request (bus := 222)
      (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137, c 143,
        c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))) first
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    obtain ⟨_, _, _, _, np, _, _, _, _, _, _, _, _, _, pre, _⟩ := scalar
    have read := live.request (bus := 228)
      (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
      (List.mem_append_left _ (by decide))
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨y', at', slot, indices, _⟩ := base.rec_read b.evaluated header row read
    rw [position, recAt] at at'
    cases at'
    exact finish (p := .auxiliary) (by decide) rfl rfl own slot np pre indices rfl

/-- **The interface records of a checked nested block.** `gates` and `scan`
are static checks of the key. They are used only for the recursion flag, and
the certificate that they read comes from the admission row of the block. -/
theorem nested_fields (interfaces : Slot.FamilyIds.Checks key) (_arities : Slot.checkImportArities key = true)
    (_data : Family.DataFields.checkInventory key = true) (recursors : Family.RecFields.Checks key)
    (gates : Gates.checkInventory key = true) (scan : SealMembers.checkInventory key = true) :
    NestedFields ids log (b.nestedBlock ids H r) where
  former := by
    have publication := checks.publication
    have certified := Publication.certified_of_admission b.evaluated publication row
      (Publication.admission_of_header b.evaluated publication row)
    have flag : (cell r.cur 186).val = (b.nestedBlock ids H r).original.recursive.toNat := by
      change _ = (cell r.cur 186 != 0).toNat
      rcases flag_bit b.evaluated gates scan (Publication.header_checked publication) row
        certified.certificate with zero | one
      · rw [zero]; rfl
      · rw [one]; rfl
    rw [← flag]
    exact b.nested_former_column ids layout setup checks row base interfaces
  ctor := b.nested_ctor_at ids layout setup checks row base interfaces
  recursor := b.nested_recursor_at ids layout setup checks row base recursors

end Header
end VLean.K.History.Batch

#print axioms VLean.K.History.NestedFields.scan_bit
#print axioms VLean.K.History.Batch.nested_former_column
#print axioms VLean.K.History.Batch.nested_ctor_at
#print axioms VLean.K.History.Batch.nested_recursor_at
#print axioms VLean.K.History.Batch.nested_fields
