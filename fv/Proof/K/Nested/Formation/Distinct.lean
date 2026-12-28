import Proof.K.Nested.Publication
import Proof.K.Nested.Formation.Distinct.Positions

/-! The constants of a nested block have distinct indices.

This is the first part of the field `fresh` of `RelaxedCertificate`, for the
block `H.publicBlock d traces r labels isK` of a header row. Each entry of the
header tables has a publication row, and this row opens the address in the slot
record of the entry to the entry's role and indices. The reader gives a slot the
index of this address. So equal indices give equal addresses, and one address
has one role and one pair of indices.

Two entries can not share a slot for the same reason. The theorems do not
compare slot numbers and do not assume that the reader separates them. The
other part of `fresh`, new indices with respect to the earlier declarations, is
not covered here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions ExportCore Core.Families
open Header (Row hdr Recovers ofNat_val val_ofNat)
open Publication (Published members_le recursor_rows rule_rows original_count original_recursor
  original_former original_ctor auxiliary_recursor index_ge rowDigest_length)
open Distinct

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables} {arena : Nat → Vector F 8}
  {slot : Digest → Nat}

/-- The reader gives each recorded slot the index of its address. -/
def ReadsAddresses (events : List Event) (traces : List (Option Trace)) (d : Decoders) (slot : Digest → Nat) :
    Prop :=
  ∀ {id : F} {fields : List F}, ((7, id :: fields), (1 : F)) ∈ events → d.slot id = slot (Address.read traces id)

theorem ReadsAddresses.of_eq (eq : d.slot = slot ∘ Address.read traces) : ReadsAddresses events traces d slot :=
  fun _ => congrFun eq _

/-- A slot record has 23 fields after its index, and the address is the last eight. -/
private theorem record_width (batch : Batch key params pvs heights traces events) {id : F} {fields : List F}
    (sent : ((7, id :: fields), (1 : F)) ∈ events) : fields.length = 23 := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, _, _, bus, row⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance ext
    (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  rw [row.fieldsEq]
  rfl

/-- The published address of a slot is the address that the reader finds. The
publication does not state the width of the address, so it is a premise. -/
theorem published_opens (batch : Batch key params pvs heights traces events)
    (reads : ReadsAddresses events traces d slot) {role i n id : F} {address : Digest}
    (width : address.length = 8) (own : Published log events r H role i n id address) :
    d.slot id = slot address ∧ Opens log role i n address := by
  obtain ⟨_, _, _, name, _, ⟨_, _, _, sent⟩, _⟩ := own.entry
  obtain ⟨_, _, _, _, bound, _, _, opened⟩ := own.opens
  have total := record_width batch sent
  simp only [List.length_cons, List.length_append, width] at total
  have prefix_ : name.length = 8 := by omega
  refine ⟨?_, bound, opened⟩
  rw [reads sent, Address.read_slot batch sent]
  simp only [List.drop_succ_cons]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]

section Header
variable (batch : Batch key params pvs heights traces events) (checked : Publication.checkInventory key = true)
  (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
  (compress : UnitCompressLogged log events) (replay : SetupReplay arena params log)
  (row : Row key params pvs traces events hdr j r) (base : Recovers key params pvs traces events r H)
include batch checked arrays get compress replay row base

/-- `Publication.entries_published` with the width of the address. The address
is a digest of eight cells of the publication row, which the statement of
`entries_published` hides. -/
theorem entries_published_width {role i n kind s arity type : F}
    (entry : Publication.Entry r H role i n kind s arity type) :
    ∃ address : Digest, address.length = 8 ∧ Published log events r H role i n s address := by
  have full := members_le row base
  cases id entry with
  | recursor at_ =>
    obtain ⟨ra, start⟩ := recursor_rows batch checked row base (List.getElem?_eq_some_iff.mp at_).1
    rw [ofNat_val] at start
    rcases start with ⟨live, block, first, rfl⟩ | ⟨live, block, first, rfl⟩
    · have own := (original_recursor batch checked compress replay row base live block first).1
      exact ⟨_, rowDigest_length _ _, own.slot_eq entry ▸ own⟩
    · have own := (auxiliary_recursor batch checked compress replay row base live block first).1
      exact ⟨_, rowDigest_length _ _, own.slot_eq entry ▸ own⟩
  | former at_ =>
    have below := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨ra, start⟩ := recursor_rows batch checked row base (Nat.lt_of_lt_of_le below full)
    rw [ofNat_val] at start
    rcases start with ⟨live, block, first, rfl⟩ | ⟨live, block, first, rfl⟩
    · have own := original_former batch checked compress replay row base arrays get live block first
      exact ⟨_, rowDigest_length _ _, own.slot_eq entry ▸ own⟩
    · have above := (auxiliary_recursor batch checked compress replay row base live block first).2.2
      omega
  | ctor at_ ctorAt =>
    have below := (List.getElem?_eq_some_iff.mp at_).1
    have recAt := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le below full)
    have count := original_count batch checked row base recAt at_
    obtain ⟨ra, start⟩ := rule_rows batch checked row base recAt
      (count ▸ (List.getElem?_eq_some_iff.mp ctorAt).1)
    rw [ofNat_val, ofNat_val] at start
    rcases start with ⟨live, block, first, rfl, rfl⟩ | ⟨live, block, first, rfl, _⟩
    · have own := (original_ctor batch checked compress replay row base live block first).1
      exact ⟨_, rowDigest_length _ _, own.slot_eq entry ▸ own⟩
    · have above := index_ge batch row base live (col := 110) block (by decide) (lo := 250) (by decide)
      omega

private theorem located_entry (reads : ReadsAddresses events traces d slot) {q : Position} {kind id arity type : F}
    (small : (code q).2.1 < 2013265921 ∧ (code q).2.2 < 2013265921)
    (entry : Publication.Entry r H (ofNat (code q).1) (ofNat (code q).2.1) (ofNat (code q).2.2)
      kind id arity type) :
    Located log slot (d.slot id) q := by
  obtain ⟨address, width, own⟩ :=
    entries_published_width batch checked arrays get compress replay row base entry
  exact ⟨small.1, small.2, address, published_opens batch reads width own⟩

/-- Each constant of the block has the index of an address that opens to the
constant's position. -/
theorem located_of_header (reads : ReadsAddresses events traces d slot) (labels : Nat → ConLeche.Name)
    (isK : Nat → Bool) :
    ∀ x ∈ placements (H.publicBlock d traces r labels isK), Located log slot x.1.index x.2 := by
  have full := members_le row base
  have locate := fun {q kind id arity type} => located_entry batch checked arrays get compress replay row base
    (log := log) (arena := arena) reads (q := q) (kind := kind) (id := id) (arity := arity) (type := type)
  have order : ∀ {i : Nat} {n : F}, i < n.val → i < 2013265921 := fun lt => Nat.lt_trans lt (Fin.isLt _)
  have zero_lt : 0 < 2013265921 := by decide
  have members : ∀ {i : Nat} {m : Member}, (H.publicBlock d traces r labels isK).original.members[i]? = some m →
      ∃ m' x, H.members[i]? = some m' ∧ H.recs[i]? = some x ∧ Header.memberOf d traces labels isK m' x = m := by
    intro i m at_
    simpa only [Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] using at_
  have size : (H.publicBlock d traces r labels isK).original.members.length = H.members.length := by
    simp only [Header.Tables.publicBlock, List.length_zipWith]
    omega
  have recursor : ∀ {i : Nat} {x : Header.RecData}, H.recs[i]? = some x →
      Located log slot (d.slot x.slot) (.recursor i) := by
    intro i x at_
    have below := base.recs_length ▸ (List.getElem?_eq_some_iff.mp at_).1
    exact locate (q := .recursor i) ⟨order below, zero_lt⟩
      (.recursor (by rw [show (code (.recursor i)).2.1 = i from rfl, val_ofNat below]; exact at_))
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨e, listed, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp listed with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨⟨m, i⟩, place, rfl⟩ := List.mem_map.mp mem
        obtain ⟨m', x, at_, _, rfl⟩ := members (List.mem_zipIdx_iff_getElem?.mp place)
        have below := base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1
        exact locate (q := .former i) ⟨order below, zero_lt⟩
          (.former (by rw [show (code (.former i)).2.1 = i from rfl, val_ofNat below]; exact at_))
      · obtain ⟨⟨m, i⟩, place, inner⟩ := List.mem_flatMap.mp mem
        obtain ⟨⟨z, n⟩, ctorMem, rfl⟩ := List.mem_map.mp inner
        obtain ⟨m', x, at_, _, rfl⟩ := members (List.mem_zipIdx_iff_getElem?.mp place)
        have ctorAt := List.mem_zipIdx_iff_getElem?.mp ctorMem
        simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at ctorAt
        obtain ⟨z', y, ctorAt, _, rfl⟩ := ctorAt
        have below := base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨count, len, _⟩ := (base.members at_).row
        have inside := len ▸ (List.getElem?_eq_some_iff.mp ctorAt).1
        exact locate (q := .ctor i n) ⟨order below, order inside⟩ (.ctor
          (by rw [show (code (.ctor i n)).2.1 = i from rfl, val_ofNat below]; exact at_)
          (by rw [show (code (.ctor i n)).2.2 = n from rfl, val_ofNat inside]; exact ctorAt))
    · obtain ⟨⟨m, i⟩, place, rfl⟩ := List.mem_map.mp mem
      obtain ⟨m', x, _, at_, rfl⟩ := members (List.mem_zipIdx_iff_getElem?.mp place)
      exact recursor at_
  · obtain ⟨⟨a, i⟩, listed, rfl⟩ := List.mem_map.mp mem
    have at_ := List.mem_zipIdx_iff_getElem?.mp listed
    simp only [Header.Tables.publicBlock, List.getElem?_map, List.getElem?_drop, Option.map_eq_some_iff] at at_
    obtain ⟨x, at_, rfl⟩ := at_
    simp only [size]
    exact recursor at_

/-- The constants of the block that a header row determines have distinct
indices, for each reader that agrees with the recorded addresses. -/
theorem indices_nodup_of_reads (good : ¬Bad log) (inj : Function.Injective slot)
    (reads : ReadsAddresses events traces d slot) (labels : Nat → ConLeche.Name) (isK : Nat → Bool) :
    ((H.publicBlock d traces r labels isK).constants.map (·.index)).Nodup :=
  nodup_of_located good inj (located_of_header batch checked arrays get compress replay row base reads labels isK)

/-- The constants of the block that a header row determines have distinct indices. -/
theorem indices_nodup (good : ¬Bad log) (inj : Function.Injective slot)
    (eq : d.slot = slot ∘ Address.read traces) (labels : Nat → ConLeche.Name) (isK : Nat → Bool) :
    ((H.publicBlock d traces r labels isK).constants.map (·.index)).Nodup :=
  indices_nodup_of_reads batch checked arrays get compress replay row base good inj (ReadsAddresses.of_eq eq)
    labels isK

/-- Each constant of the block has a package address of its role. This is the
address evidence of the block in `Point.Recorded`. It needs neither a log
without collisions nor an injective assignment. -/
theorem bound_of_header {refs : References} (reads : ReadsAddresses events traces d refs.slot)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool) :
    Point.BoundDeclaration log refs (.nested (H.publicBlock d traces r labels isK)) :=
  bound_of_located (located_of_header batch checked arrays get compress replay row base reads labels isK)

/-- A recorded history stays recorded after the block, when the shared names are
the names of the constants. -/
theorem recorded_of_header {refs : References} (reads : ReadsAddresses events traces d refs.slot)
    {labels : Nat → ConLeche.Name} {isK : Nat → Bool} {name : Nat → ConLeche.Name}
    {ds : List Core.Admission.Declaration} (prior : Point.Recorded log refs name ds)
    (named : ∀ c ∈ (H.publicBlock d traces r labels isK).constants, name c.index = c.name) :
    Point.Recorded log refs name (.nested (H.publicBlock d traces r labels isK) :: ds) where
  named := by
    intro i n mem
    rcases List.mem_append.mp (show (i, n) ∈
      (Core.Admission.Declaration.nested (H.publicBlock d traces r labels isK)).constants ++
        TermAdmission.historyEntries ds from mem) with own | past
    · obtain ⟨constant, among, eq⟩ := List.mem_map.mp own
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact named constant among
    · exact prior.named past
  bound := by
    intro declaration mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact bound_of_header batch checked arrays get compress replay row base reads labels isK
    · exact prior.bound earlier

end Header

#print axioms published_opens
#print axioms entries_published_width
#print axioms located_of_header
#print axioms indices_nodup_of_reads
#print axioms indices_nodup
#print axioms bound_of_header
#print axioms recorded_of_header

end VLean.K.Nested.Formation
