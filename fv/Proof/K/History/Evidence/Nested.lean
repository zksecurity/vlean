import Proof.J0.AddressHeader
import Proof.K.History.Evidence
import Proof.EndToEnd.Readback.Recursors.Nested

/-! The address facts of a nested block that a batch checks.

Every entry of the recovered header tables has a publication row, and all
these rows open one block root and one interface root, so the addresses of the
block share one bound root (`nested_bound_root`). The block root hashes the
dimensions of the header and one digest for each member. The universe count of
each entry is in the slot record that its publication row reads, and the
address of a slot determines this count (`Slot.FamilyIds.arity_of_slot`).

The premises are the checked header row, its recovered tables and static
checks of the key. The block is not assumed to be in the history, and no
constructor-owner request is used. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core.Families Core.Families.Nested
open Nested Nested.Formation
open Nested.Formation.SourceGroup (Rooted blockHeader)
open Family.Parent (ParentChecks PairAt blockHashes interface_unique checkInterface)
open Header (MemData RecData CtorData ofNat_val val_ofNat)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

/-- A universe count read from the slot record holds for the index of the slot. -/
theorem count_of_publication (layout : Layout key) (setup : Setup params log)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    {id kind arity type rank : F} {name address : Digest}
    (record : Publication.SlotAt b.events id kind arity type rank name address)
    (member : kind ∈ ([4, 5, 6] : List F)) :
    CountAt ids log ((b.localReader ids).slot id) arity.val := by
  obtain ⟨_, _, _, sent⟩ := record
  refine ⟨arity, ?_, rfl⟩
  change Slot.FamilyIds.Arity log (ids.address (ids.slot (Address.read b.w.traces id))) arity
  rw [ids.address_slot]
  exact Slot.FamilyIds.arity_of_slot b layout setup interfaces arities sent member

/-- The role of an entry determines its kind and its universe count. -/
theorem entry_columns {role i i' n n' kind kind' id id' arity arity' type type' : F}
    (left : Publication.Entry r H role i n kind id arity type)
    (right : Publication.Entry r H role i' n' kind' id' arity' type') :
    kind = kind' ∧ arity = arity' ∧ kind' ∈ ([4, 5, 6] : List F) := by
  have columns : ∀ {i n kind id arity type : F}, Publication.Entry r H role i n kind id arity type →
      (role = 0 ∧ kind = 4 ∧ arity = cell r.cur 136) ∨ (role = 1 ∧ kind = 5 ∧ arity = cell r.cur 136) ∨
      (role = 2 ∧ kind = 6 ∧ arity = cell r.cur 102 + cell r.cur 136) := by
    intro i n kind id arity type entry
    cases entry <;> simp
  rcases columns left with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;>
    rcases columns right with ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ <;>
    first
    | exact ⟨rfl, rfl, by decide⟩
    | exact absurd (a.symm.trans b) (by decide)

section Header
variable (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)

include layout setup row base

/-- The index of a nested block entry is the slot of its published address. -/
theorem nested_published (inv : Publication.checkInventory key = true)
    {role i n kind id arity type : F} (entry : Publication.Entry r H role i n kind id arity type) :
    Publication.Published log b.events r H role i n id (ids.address ((b.localReader ids).slot id)) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨address, width, own⟩ := entries_published_width b.evaluated inv layout.judgments.arrays
    layout.judgments.get b.logged replay row base entry
  have index := (published_opens b.evaluated (b.local_addresses ids) width own).1
  rw [index, ids.address_slot]
  exact own

/-- Every entry has the universe count of its role at its index. -/
theorem nested_count (inv : Publication.checkInventory key = true)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    {role i n kind id arity type : F} (entry : Publication.Entry r H role i n kind id arity type) :
    CountAt ids log ((b.localReader ids).slot id) arity.val := by
  obtain ⟨kind', arity', _, _, entry', record, _⟩ :=
    (b.nested_published ids layout setup row base inv entry).entry
  obtain ⟨rfl, rfl, member⟩ := entry_columns entry entry'
  exact b.count_of_publication ids layout setup interfaces arities record member

include checks

/-- All entries are addressed under the bound root of one block root and one
interface root, and the block root hashes the header and the member digests. -/
theorem nested_bound_root : ∃ (root roots bound : Digest) (specs : List Digest),
    specs.length = H.members.length ∧
    Absorb log zero (blockHeader (cell r.cur 136) (cell r.cur 121)
      (ofNat H.members.length) :: specs) root ∧
    Hash log 58 [root, roots] bound ∧
    ∀ {role i n kind id arity type : F}, Publication.Entry r H role i n kind id arity type →
      Absorb log zero [address![54, role, i, n], bound]
        (ids.address ((b.localReader ids).slot id)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := checks.publication
  have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
  have pos : 0 < H.members.length := by
    rw [base.members_length]
    exact (Header.header_facts store row).members_pos
  have first := b.nested_published ids layout setup row base inv
    (.former (i := ofNat 0) (x := H.members[0]) (List.getElem?_eq_getElem pos))
  obtain ⟨root, _, opened, roots, bound, sent, payload, _⟩ := first.opens
  obtain ⟨states, members, chain, _⟩ := id opened
  refine ⟨root, roots, bound, states.map Prod.fst, by rw [List.length_map, members.length_eq],
    chain, payload, ?_⟩
  intro role i n kind id arity type entry
  obtain ⟨_, _, opened', _, _, sent', payload', address⟩ :=
    (b.nested_published ids layout setup row base inv entry).opens
  have same : Publication.BlockHashes b.events :=
    blockHashes b.evaluated checks.relative layout.judgments replay setup.functional b.logged
  obtain rfl := opened.same b.evaluated same setup.functional opened'
  have interface : checkInterface key = true := by
    have rows := checks.rows
    simp only [Family.Parent.checkInventory, Bool.and_eq_true] at rows
    exact rows.1.1.1
  obtain rfl := interface_unique b.evaluated interface (Publication.header_checked inv) sent sent'
  obtain rfl := Slot.CtorPositions.absorb_functional setup.functional payload payload'
  exact address

omit layout setup checks row in
/-- The members of the block, with their entries in the tables. -/
theorem nested_member {i : Nat} {m : Core.Families.Member}
    (at_ : (b.nestedBlock ids H r).original.members[i]? = some m) :
    ∃ x y, H.members[(ofNat i).val]? = some x ∧ H.recs[(ofNat i).val]? = some y ∧ (ofNat i).val = i ∧
      m = Header.memberOf (b.localReader ids) b.w.traces ids.name (fun _ => false) x y := by
  simp only [nestedBlock, Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] at at_
  obtain ⟨x, y, memAt, recAt, rfl⟩ := at_
  have index : (ofNat i).val = i :=
    val_ofNat (i := cell r.cur 99) (by
      rw [← base.members_length]
      exact (List.getElem?_eq_some_iff.mp memAt).1)
  exact ⟨x, y, by rwa [index], by rwa [index], index, rfl⟩

omit layout setup checks row in
/-- The constructors of a member, with their entries in the tables. -/
theorem nested_ctor {i n : Nat} {x : MemData} {y : RecData} {k : Constructor}
    (memAt : H.members[i]? = some x)
    (at_ : (Header.memberOf (b.localReader ids) b.w.traces ids.name (fun _ => false) x y).ctors[n]? = some k) :
    ∃ z, x.ctors[(ofNat n).val]? = some z ∧ k.index = (b.localReader ids).slot z.slot := by
  simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at at_
  obtain ⟨z, _, ctorAt, _, rfl⟩ := at_
  obtain ⟨count, size, _⟩ := (base.members memAt).row
  have index : (ofNat n).val = n :=
    val_ofNat (i := count) (by rw [size]; exact (List.getElem?_eq_some_iff.mp ctorAt).1)
  exact ⟨z, by rwa [index], rfl⟩

/-- The original block is rooted in logged evidence. -/
theorem nested_rooted : ∃ root roots,
    Rooted log ids.slot (SourceGroup.ofBlock (b.nestedBlock ids H r).original) root roots := by
  obtain ⟨root, roots, bound, specs, len, chain, payload, opens⟩ :=
    b.nested_bound_root ids layout setup checks row base
  refine ⟨root, roots, ⟨_, _, _, specs, rfl, rfl, ?_, chain⟩, ?_⟩
  · rw [len]
    simp only [SourceGroup.ofBlock, nestedBlock, Header.Tables.publicBlock, List.length_map,
      List.length_zipWith]
    exact (Nat.min_eq_left (Publication.members_le row base)).symm
  · intro i m at_
    simp only [SourceGroup.ofBlock, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨m, at_, rfl⟩ := at_
    obtain ⟨x, y, memAt, _, index, rfl⟩ := b.nested_member ids base at_
    refine ⟨ofNat i, _, index, ⟨bound, payload, opens (.former memAt)⟩, ?_⟩
    change ids.slot (Address.read b.w.traces x.slot) = ids.slot (ids.address (ids.slot _))
    rw [ids.address_slot]

/-- The address of each constructor forms a pair with the address of its type. -/
theorem nested_pairs {m : Core.Families.Member} (mem : m ∈ (b.nestedBlock ids H r).original.members)
    {n : Nat} {k : Constructor} (at_ : m.ctors[n]? = some k) :
    PairAt log (ids.address m.former.index) (ids.address k.index) n := by
  obtain ⟨_, _, bound, _, _, _, _, opens⟩ := b.nested_bound_root ids layout setup checks row base
  obtain ⟨i, listed⟩ := List.getElem?_of_mem mem
  obtain ⟨x, y, memAt, _, _, rfl⟩ := b.nested_member ids base listed
  obtain ⟨z, ctorAt, index⟩ := b.nested_ctor ids base memAt at_
  rw [index]
  exact ⟨ofNat i, bound, opens (.former memAt), opens (.ctor memAt ctorAt)⟩

/-- The address facts of a checked nested block. -/
theorem nested_evidence (interfaces : Slot.FamilyIds.Checks key)
    (arities : Slot.checkImportArities key = true) :
    NestedEvidence ids log (b.nestedBlock ids H r) := by
  have count := fun {role i n kind id arity type} =>
    b.nested_count ids layout setup row base checks.publication interfaces arities
      (role := role) (i := i) (n := n) (kind := kind) (id := id) (arity := arity) (type := type)
  have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
  have large := (Syntax.recursor_arity (H := H) store ids.name (fun _ => false) row).2
  constructor
  · refine ⟨b.nested_rooted ids layout setup checks row base,
      fun m mem _ _ at_ => b.nested_pairs ids layout setup checks row base mem at_, ?_⟩
    intro e mem
    rcases List.mem_append.mp mem with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        exact count (.former memAt)
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨k, n⟩, kth, rfl⟩ := List.mem_map.mp inside
        obtain ⟨x, y, memAt, _, _, rfl⟩ :=
          b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        obtain ⟨z, ctorAt, index⟩ := b.nested_ctor ids base memAt (List.mem_zipIdx_iff_getElem?.mp kth)
        change CountAt ids log k.index _
        rw [index]
        exact count (.ctor memAt ctorAt)
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp recursor
      obtain ⟨x, y, _, recAt, _, rfl⟩ :=
        b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
      have own := count (.recursor recAt)
      rw [large] at own
      exact own
  · intro a mem
    simp only [nestedBlock, Header.Tables.publicBlock, List.mem_map] at mem
    obtain ⟨x, inside, rfl⟩ := mem
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    have index : (ofNat i).val = i :=
      val_ofNat (i := cell r.cur 124) (by
        rw [← base.recs_length]
        exact (List.getElem?_eq_some_iff.mp recAt).1)
    have own := count (.recursor (i := ofNat i) (x := x) (by rwa [index]))
    rw [large] at own
    exact own

end Header
end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_bound_root
#print axioms VLean.K.History.Batch.nested_count
#print axioms VLean.K.History.Batch.nested_rooted
#print axioms VLean.K.History.Batch.nested_pairs
#print axioms VLean.K.History.Batch.nested_evidence
