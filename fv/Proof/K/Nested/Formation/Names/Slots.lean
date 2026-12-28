import Proof.K.Nested.Publication
import Proof.K.GroupedExport.Heads
import Proof.K.Family.Direct.Commitment

/-! The recursor names in the slot records of a nested block.

Each recursor of the header tables has a row that computes the head of its
interface. This row reads the name of an inductive type of the block, hashes
the suffix `rec` or `rec_k` under it, and equates the result with the name in
the recursor's slot record. The theorems here give the two name digests of
each entry and the hash that relates them. They do not decode a name. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Names
open Swirl J0 Expressions ExportCore GroupedExport
open Judgment.Normal (Active)
open Publication (RecursorRow record_agree entry_unique member_slot recursor_slot publisher_active
  publishType publishAux)
open Header (Row hdr Recovers Tables MemData RecData)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {j : Nat} {T : Tables} {arena : Nat → Vector F 8}

/-- The name digest in the record of a slot. The seven fields before it are the
kind, the universe count, the type, the value and its flag, the axiom set and
the rank. The eight fields after it are the address. -/
def SlotName (events : List Event) (slot : F) (name : Digest) : Prop :=
  ∃ kind fields, ((7, slot :: kind :: fields), (1 : F)) ∈ events ∧ (fields.drop 6).take 8 = name

/-- A batch reads one name at a slot. -/
theorem SlotName.unique (batch : Batch key params pvs heights traces events) {slot : F} {x y : Digest}
    (left : SlotName events slot x) (right : SlotName events slot y) : x = y := by
  obtain ⟨_, _, sent, rfl⟩ := left
  obtain ⟨_, _, sent', rfl⟩ := right
  rw [(List.cons.inj (record_agree batch (by decide) sent sent')).2]

/-- The first block of the name `n.s`, for a string of at most six characters:
the tag 33, the length, and the code points with zeros after them. -/
def stringHeader (s : String) : Digest :=
  33 :: ofNat s.toList.length ::
    (s.toList.map (fun x => ofNat x.toNat) ++ List.replicate (6 - s.toList.length) 0)

/-- The digest `name` is the hash of the string `s` under the digest `parent`. -/
def Suffixed (log : Log) (parent : Digest) (s : String) (name : Digest) : Prop :=
  Absorb log zero [stringHeader s, parent] name

/-- The name digests of the original recursor at `m` and `x`. -/
def OriginalName (log : Log) (events : List Event) (m : MemData) (x : RecData) : Prop :=
  ∃ former recursor, SlotName events m.slot former ∧ SlotName events x.slot recursor ∧
    Suffixed log former "rec" recursor

/-- The name digests of the auxiliary recursor `x`, the `n`-th from one. The
prefix is the name of the first type of the block. The circuit spells at most
two digits. -/
def AuxiliaryName (log : Log) (events : List Event) (first : MemData) (n : Nat) (x : RecData) : Prop :=
  n ≤ 99 ∧ ∃ former recursor, SlotName events first.slot former ∧ SlotName events x.slot recursor ∧
    Suffixed log former ("rec_" ++ toString n) recursor

/-- The names of all recursors of the header tables, by position. -/
structure RecursorNames (log : Log) (events : List Event) (T : Tables) : Prop where
  original : ∀ {i : Nat} {m x}, T.members[i]? = some m → T.recs[i]? = some x → OriginalName log events m x
  auxiliary : ∀ {n : Nat} {first x}, T.members[0]? = some first → T.recs[T.members.length + n]? = some x →
    AuxiliaryName log events first (n + 1) x

/-! ## The two suffixes -/

theorem rec_header : stringHeader "rec" = [33, 3, 114, 101, 99, 0, 0, 0] := by decide

private theorem digit_headers : ∀ t < 10, ∀ o < 10, 0 < o + 10 * t →
    Heads.suffix (if t = 0 then 0 else 1) (ofNat t) (ofNat o) =
      stringHeader ("rec_" ++ toString (o + 10 * t)) := by
  decide

theorem suffix_header {two tens ones : F} (ht : tens.val < 10) (ho : ones.val < 10)
    (flag : two = 0 ∧ tens = 0 ∨ two = 1 ∧ tens ≠ 0) (positive : 0 < ones.val + 10 * tens.val) :
    Heads.suffix two tens ones = stringHeader ("rec_" ++ toString (ones.val + 10 * tens.val)) := by
  have at_ := digit_headers _ ht _ ho positive
  rw [Header.ofNat_val, Header.ofNat_val] at at_
  rw [← at_]
  congr 1
  rcases flag with ⟨rfl, rfl⟩ | ⟨rfl, some⟩
  · rfl
  · exact (ite_eq_right fun none => some (Fin.ext none)).symm

/-! ## The rows that compute a recursor head -/

/-- A row that computes the head of the interface of the recursor at `i`, in
the block and first rank of the header row. -/
structure HeadRow (key : OracleCircuit) (params : Array F) (events : List Event) (b f i : F)
    (s : Nested.Start) (a : Air) (r : Frame) (out : List Event) : Prop where
  known : s ∈ Nested.starts
  answer : Answer key params events s.site a r out
  block : cell r.cur 67 = b
  first : cell r.cur s.family = f
  member : cell r.cur s.member = i

/-- Each state of the rule chain of a recursor extends the head that such a
row computes. -/
theorem headRow_of_inner (batch : Batch key params pvs heights traces events)
    (nested : Nested.checkInventory key = true) (compress : UnitCompressLogged log events)
    {b f i n o : F} {state : Digest}
    (sent : ((413, b :: f :: i :: n :: o :: state), (1 : F)) ∈ events) :
    ∃ s a r out, HeadRow key params events b f i s a r out ∧
      ∃ rules, Absorb log (rowDigest r (s.head.state + 16)) rules state := by
  simp only [Nested.checkInventory, Bool.and_eq_true] at nested
  obtain ⟨origin, rules, ⟨s, known, a, r, out, answer, eq⟩, same, chain⟩ :=
    chain_of_local Nested.rank Nested.fixed Nested.state
      (fun m => ∃ s ∈ Nested.starts, Origin key params events s.site m)
      (Nested.step batch nested.1 compress) sent
  have checked : s.check a = true := answer.checked
  simp only [Nested.Start.check, Bool.and_eq_true] at checked
  have live : cell r.cur s.gate = 1 := answer.live
  have copy := Nested.tied_digest checked.1.2 answer.accepted live
  have provided : origin = [cell r.cur 67, cell r.cur s.family, cell r.cur s.member, 0,
      cell r.cur s.rules] ++ rowDigest r (s.head.state + 16) := by
    rw [← eq, ← copy]
    simp only [Nested.Start.site, Nested.Start.provider, List.map_append, List.map_cons, List.map_nil,
      total, rowDigest, Limbs.exprs, List.map_map, Function.comp_def]
  subst provided
  simp only [Nested.fixed, List.take, List.drop, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at same
  exact ⟨s, a, r, out, ⟨known, answer, same.1, same.2.1, same.2.2.1⟩, rules, chain⟩

section Rows
variable (batch : Batch key params pvs heights traces events)
  (checked : Publication.checkInventory key = true) (arrays : Arrays.checkInventory key = true)
  (get : Arrays.checkGet key = true) (nested : Nested.checkInventory key = true)
  (compress : UnitCompressLogged log events)
  (replay : SetupReplay arena params log) (h : Row key params pvs traces events hdr j r)
  (tables : Recovers key params pvs traces events r T)
include batch checked compress h tables

include nested in
/-- Every recursor of the tables has a row that computes its head. -/
theorem headRow_of_entry {i : Nat} (below : i < T.recs.length) :
    ∃ s a ra out, HeadRow key params events (cell r.cur 56) (cell r.cur 80) (ofNat i) s a ra out := by
  obtain ⟨ra, start⟩ := Publication.recursor_rows batch checked h tables below
  rcases start with ⟨live, block, first, same⟩ | ⟨live, block, first, same⟩
  · have last := live.request (bus := 413)
      (message := [c 67, c 118, c 121, c 181, c 160] ++ Publication.digest 321)
      (List.mem_append_left _ (by decide))
    simp only [List.cons_append, List.nil_append, List.map_cons, total, block, first, same] at last
    obtain ⟨s, a, r0, out, row, _⟩ := headRow_of_inner batch nested compress last
    exact ⟨s, a, r0, out, row⟩
  · have last := live.request (bus := 413)
      (message := [c 67, c 107, c 110, c 170, c 149] ++ Publication.digest 303)
      (List.mem_append_left _ (by decide))
    simp only [List.cons_append, List.nil_append, List.map_cons, total, block, first, same] at last
    obtain ⟨s, a, r0, out, row, _⟩ := headRow_of_inner batch nested compress last
    exact ⟨s, a, r0, out, row⟩

omit compress h tables in
/-- The row of selector 52 is a publication row, and so is the row of selector 53. -/
theorem HeadRow.active {i : F} {s : Nested.Start} {a : Air} {ra : Frame} {out : List Event}
    (row : HeadRow key params events (cell r.cur 56) (cell r.cur 80) i s a ra out) :
    (s.gate = 52 ∧ s.slot = 184 ∧ s.family = 118 ∧ s.member = 121 ∧ Active params events publishType ra) ∨
    (s.gate = 53 ∧ s.slot = 176 ∧ s.family = 107 ∧ s.member = 110 ∧ Active params events publishAux ra) := by
  have known := row.known
  have answer := row.answer
  simp only [Nested.starts, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · exact .inl ⟨rfl, rfl, rfl, rfl, publisher_active batch checked (m := publishType)
      (by simp [Publication.publishers]) answer.member answer.airId answer.accepted answer.included answer.live⟩
  · exact .inr ⟨rfl, rfl, rfl, rfl, publisher_active batch checked (m := publishAux)
      (by simp [Publication.publishers]) answer.member answer.airId answer.accepted answer.included answer.live⟩

include replay in
/-- The slot that a head row reads is the slot of the recursor table at the
same position, so the name in this slot record is the name of the table entry. -/
theorem HeadRow.slotName {i : Nat} {x : RecData} (at_ : T.recs[i]? = some x) {s : Nested.Start} {a : Air}
    {ra : Frame} {out : List Event}
    (row : HeadRow key params events (cell r.cur 56) (cell r.cur 80) (ofNat i) s a ra out) :
    SlotName events x.slot (rowDigest ra (s.slot + 8)) ∧
      (s.gate = 52 ↔ i < T.members.length) := by
  have index : (ofNat i).val = i :=
    Header.val_ofNat (tables.recs_length ▸ (List.getElem?_eq_some_iff.mp at_).1)
  have entry : Publication.Entry r T 2 (ofNat i) 0 6 x.slot (cell r.cur 102 + cell r.cur 136) x.type :=
    .recursor (index.symm ▸ at_)
  rcases row.active batch checked with ⟨gate, slot, family, member, live⟩ |
    ⟨gate, slot, family, member, live⟩
  · obtain ⟨own, _, below⟩ := Publication.original_recursor batch checked compress replay h tables live
      row.block (family ▸ row.first)
    have at' : cell ra.cur 121 = ofNat i := member ▸ row.member
    rw [at'] at own below
    rw [index] at below
    rw [slot, ← own.slot_eq entry, gate]
    exact ⟨⟨_, _, live.record (bus := 7) (start := 184) (width := 24)
      (List.mem_append_left _ (by decide)), rfl⟩, by simp [below]⟩
  · obtain ⟨own, _, above⟩ := Publication.auxiliary_recursor batch checked compress replay h tables live
      row.block (family ▸ row.first)
    have at' : cell ra.cur 110 = ofNat i := member ▸ row.member
    rw [at'] at own above
    rw [index] at above
    rw [slot, ← own.slot_eq entry, gate]
    exact ⟨⟨_, _, live.record (bus := 7) (start := 176) (width := 24)
      (List.mem_append_left _ (by decide)), rfl⟩, by simp [above]⟩

include arrays get replay in
/-- The head row of an original member hashes `rec` under the name of the
member's own inductive type. -/
theorem HeadRow.original {i : Nat} {m : MemData} {x : RecData} (memAt : T.members[i]? = some m)
    (at_ : T.recs[i]? = some x) {s : Nested.Start} {a : Air} {ra : Frame} {out : List Event}
    (heads : Heads.checkInventory key = true)
    (row : HeadRow key params events (cell r.cur 56) (cell r.cur 80) (ofNat i) s a ra out) :
    OriginalName log events m x := by
  have below := (List.getElem?_eq_some_iff.mp memAt).1
  have index : (ofNat i).val = i := Header.val_ofNat (tables.members_length ▸ below)
  obtain ⟨own, side⟩ := row.slotName batch checked compress replay h tables at_
  have gate := side.mpr below
  rcases row.active batch checked with ⟨_, slot, family, member, live⟩ | ⟨other, _⟩
  swap
  · exact absurd (gate.symm.trans other) (by decide)
  rw [slot] at own
  have at' : cell ra.cur 121 = ofNat i := member ▸ row.member
  have former := Publication.original_former batch checked compress replay h tables arrays get live
    row.block (family ▸ row.first)
  rw [at'] at former
  have source : cell ra.cur 74 = m.slot := former.slot_eq (.former (index.symm ▸ memAt))
  have record := live.record (bus := 7) (start := 74) (width := 24) (List.mem_append_left _ (by decide))
  have shape := List.all_eq_true.mp heads a row.answer.member
  simp only [show a.id = 242 from row.answer.airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true]
    at shape
  have named := shape.1
  simp only [Heads.originalShape, Bool.and_eq_true, List.contains_iff_mem] at named
  have hashed := Family.Direct.open_setup (count := c 52) (slot := 12) (out := 331) (right := (Limbs.row 82).exprs)
    (Family.Direct.headers_of_replay replay).recName compress (by simp [Limbs.exprs]) live.live
    (row.answer.included _ (L.row_emit row.answer.accepted named.1.1.2))
  have copy := Nested.tied_digest named.1.2 row.answer.accepted live.live
  have parent : (Limbs.row 82).exprs.map (total params ra) = rowDigest ra 82 := by
    simp only [Limbs.exprs, List.map_map, Function.comp_def, total, rowDigest]
  rw [parent, ← copy] at hashed
  change ((7, cell ra.cur 74 :: cell ra.cur 75 :: L.cols ra.cur 76 22), (1 : F)) ∈ events at record
  rw [source] at record
  refine ⟨_, _, ⟨_, _, record, rfl⟩, own, ?_⟩
  rw [Suffixed, rec_header]
  exact hashed

include arrays get replay in
/-- The head row of the `n`-th auxiliary recursor hashes `rec_n` under the name
of the first inductive type. Its decimal digits spell `n`. -/
theorem HeadRow.auxiliary {n : Nat} {first : MemData} {x : RecData}
    (firstAt : T.members[0]? = some first) (at_ : T.recs[T.members.length + n]? = some x)
    {s : Nested.Start} {a : Air} {ra : Frame} {out : List Event}
    (heads : Heads.checkInventory key = true)
    (row : HeadRow key params events (cell r.cur 56) (cell r.cur 80) (ofNat (T.members.length + n)) s a ra
      out) :
    AuxiliaryName log events first (n + 1) x := by
  have below := (List.getElem?_eq_some_iff.mp at_).1
  have index : (ofNat (T.members.length + n)).val = T.members.length + n :=
    Header.val_ofNat (tables.recs_length ▸ below)
  have size : (ofNat T.members.length).val = T.members.length := by
    rw [tables.members_length, Header.ofNat_val]
  obtain ⟨own, _⟩ := row.slotName batch checked compress replay h tables at_
  obtain ⟨name, _⟩ := Heads.named_of_row batch arrays heads row.known row.answer.member row.answer.airId
    row.answer.accepted row.answer.included row.answer.live compress
  rw [row.block, row.member] at name
  have sized : ∀ {len : F}, Heads.BlockSize events (cell r.cur 56) len → len = ofNat T.members.length := by
    rintro len ⟨_, _, _, _, sent⟩
    have record := h.active.record (bus := 5) (start := 56) (width := 7) (by decide)
    have length := Publication.block_length batch h tables (r' := r) (start := 56) rfl record
    change ((5, cell r.cur 56 :: L.cols r.cur 57 6), (1 : F)) ∈ events at record
    have same := record_agree batch (by decide) sent record
    have at_ := congrArg (fun l : List F => l[3]?) same
    exact (Option.some.inj at_).trans length
  rcases name with ⟨_, _, len, _, block, less, _⟩ |
    ⟨source, state, len, two, tens, ones, named, block, _, value, ht, ho, flag, first', second⟩
  · rw [sized block, size, index] at less
    omega
  have total_ : n + 1 = ones.val + 10 * tens.val := by
    rw [sized block] at value
    have h1 : ones + tens * 10 = ofNat (n + 1) := by
      rw [← value]
      apply Fin.ext
      have small := (ofNat (T.members.length + n)).isLt
      rw [index] at small
      have e : (1 : F) + ofNat T.members.length * -1 + ofNat (T.members.length + n) =
          1 + (ofNat (T.members.length + n) - ofNat T.members.length) := by grind
      rw [e, Fin.val_add, Fin.sub_val_of_le (by rw [Fin.le_def, size, index]; omega), size, index]
      simp only [ofNat, Fin.val_ofNat]
      change (1 + (T.members.length + n - T.members.length)) % 2013265921 = _
      congr 1
      omega
    have h2 := congrArg Fin.val h1
    rw [Fin.val_add, Fin.val_mul] at h2
    change (ones.val + tens.val * 10 % 2013265921) % 2013265921 = (n + 1) % 2013265921 at h2
    have bound := (cell r.cur 124).isLt
    rw [tables.recs_length] at below
    omega
  obtain ⟨entry, tag, ind, rest, fields, get', expr, slot, rfl⟩ := named
  obtain ⟨⟨entry', rest', getFirst, const⟩, _, _, _, _, _, tail, record, _⟩ :=
    member_slot batch (Publication.header_checked checked) h tables firstAt
  cases entry_unique batch arrays get get' getFirst
  have target := (List.cons.inj (List.cons.inj (record_agree batch (by decide) expr const)).2).1
  rw [target] at slot
  have fieldsEq := record_agree batch (by decide) slot record
  subst fieldsEq
  refine ⟨by omega, _, _, ⟨_, _, record, rfl⟩, own, ?_⟩
  rw [total_, Suffixed, ← suffix_header ht ho flag (by omega)]
  exact .step first' (.step second .done)

include arrays get nested replay in
/-- The header tables of a nested block with the names in their slot records:
each recursor has the name that the circuit hashes for its position. -/
theorem recursorNames (heads : Heads.checkInventory key = true) : RecursorNames log events T where
  original := by
    intro i m x memAt at_
    obtain ⟨s, a, ra, out, row⟩ := headRow_of_entry batch checked nested compress h tables
      (List.getElem?_eq_some_iff.mp at_).1
    exact row.original batch checked arrays get compress replay h tables memAt at_ heads
  auxiliary := by
    intro n first x firstAt at_
    obtain ⟨s, a, ra, out, row⟩ := headRow_of_entry batch checked nested compress h tables
      (List.getElem?_eq_some_iff.mp at_).1
    exact row.auxiliary batch checked arrays get compress replay h tables firstAt at_ heads

end Rows

end VLean.K.Nested.Formation.Names
