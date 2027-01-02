import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Match.Block.Coordinates

/-! The objects that the encoder makes for one member of a block.

Each member has a relative address, an interface, an interface item and a
public address. `MemberRow` keeps the four together with the member, so that a
fact about one position of the block does not need parallel lists. The digest
of the interface is not opened here. `InfoRun` keeps the run that made it. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open J0 (Absorb)
open J0.Encoding (unpack)
open private Member.address BlockShape.projection from Proof.EndToEnd.Encoder.Declaration
open private preimage limbs from Proof.EndToEnd.Encoder.Term
open private build_bind_iff Preserves preserves_memberInfo from Proof.EndToEnd.EncodingSchedule

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {i : Ref}
    {addresses : Addresses} {b : BlockShape} {m : Member}

/-- The small fields of an object do not wrap in the field. -/
theorem object_small {tag : Nat} {fields refs : List Nat}
    (built : (object tag fields refs).run s = some (i, f)) : ∀ n ∈ fields, (ofNat n).val = n := by
  obtain ⟨_, _, step, _⟩ := build_bind_iff.mp built
  simp only [objectPreimage, preimage] at step
  obtain ⟨_, _, _, run⟩ := build_bind_iff.mp step
  obtain ⟨_, _, check, _⟩ := build_bind_iff.mp run
  have ok := (Bool.and_eq_true_iff.mp (built_require check).1).2
  intro n mem
  have small : n < 2 ^ 30 := of_decide_eq_true (List.all_eq_true.mp ok n mem)
  exact Nat.mod_eq_of_lt (by omega : n < 2013265921)

/-- An object with the fields of a member opens to its coordinates. They come
after the given words: the scope and the version in a public address, and
nothing in the other objects. -/
theorem member_absorb {tag : Nat} (words : List Nat) {refs : List Ref}
    (built : (object tag (words ++ m.fields) refs).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ m.Fits ∧
      Absorb log J0.zero (unpack (limbs (tag :: (words ++ m.fields))) :: refs.map (digestAt ds))
        (digestAt ds i) := by
  obtain ⟨before, opened⟩ := h.object built
  refine ⟨before, ?_, opened⟩
  have small := object_small built
  change [(ofNat m.role).val, (ofNat m.i).val, (ofNat m.j).val] = m.fields
  rw [small _ (by simp [Member.fields]), small _ (by simp [Member.fields]),
    small _ (by simp [Member.fields])]
  rfl

/-- A run that made the interface of the member. The log has all the hashes of
the schedule after the run, so each reader of a term, a level or a name can
start from this run. `scope` is the address table that the run used. -/
structure InfoRun (log : J0.Log) (ds : Array Digest) (b : BlockShape) (scope : Addresses)
    (m : Member) (info : Ref) (start finish : Schedule) : Prop where
  run : (memberInfo b scope m).run start = some (info, finish)
  wellFormed : start.WellFormed
  before : Logged log ds start
  after : Logged log ds finish

/-- The members and their objects, in the order of the block. -/
structure MemberRow where
  member : Member
  relative : Address
  info : Ref
  item : Ref
  address : Address

/-- The entry of the relative table. It names the member inside its block. -/
def MemberRow.inner (r : MemberRow) : ConLeche.Name × Address := (r.member.cv.name, r.relative)

/-- The entry of the table that later declarations use. -/
def MemberRow.outer (r : MemberRow) : ConLeche.Name × Address := (r.member.cv.name, r.address)

/-- The item of the interface root that holds this member. -/
def MemberRow.listed (ds : Array Digest) (r : MemberRow) : K.Slot.FamilyIds.Item :=
  ⟨r.member.coords, digestAt ds r.info, digestAt ds r.item⟩

/-- The openings of the objects of a member, where `block` is the bound digest
of the block and `scope` is the address table of the interfaces. -/
structure MemberRow.Opened (log : J0.Log) (ds : Array Digest) (b : BlockShape)
    (scope : Addresses) (block : Ref) (r : MemberRow) : Prop where
  fits : r.member.Fits
  /-- The record behind the relative digest has the metadata of the member. -/
  innerRecord : r.relative =
    Member.address r.member r.relative.digest (BlockShape.projection b r.member)
  /-- The relative digest has the coordinates and no payload. -/
  relative : Absorb log J0.zero
    [[60, r.member.coords.1, r.member.coords.2.1, r.member.coords.2.2, 0, 0, 0, 0]]
    (digestAt ds r.relative.digest)
  info : ∃ start finish, InfoRun log ds b scope r.member r.info start finish
  item : (r.listed ds).Opens log
  outerRecord : r.address =
    Member.address r.member r.address.digest (BlockShape.projection b r.member)
  address : Absorb log J0.zero
    [address![54, r.member.coords.1, r.member.coords.2.1, r.member.coords.2.2],
      digestAt ds block] (digestAt ds r.address.digest)

/-- An entry of one of the two tables, before the rows are assembled. -/
structure TableEntry (log : J0.Log) (ds : Array Digest) (b : BlockShape) (tag : Nat)
    (words : List Nat) (refs : List Ref) (m : Member) (pair : ConLeche.Name × Address) : Prop where
  name : pair.1 = m.cv.name
  fits : m.Fits
  record : pair.2 = Member.address m pair.2.digest (BlockShape.projection b m)
  opened : Absorb log J0.zero
    (unpack (limbs (tag :: (words ++ m.fields))) :: refs.map (digestAt ds)) (digestAt ds pair.2.digest)

theorem entry_of_run {tag : Nat} (words : List Nat) {refs : List Ref} {pair : ConLeche.Name × Address}
    (built : (do
      let a ← object tag (words ++ m.fields) refs
      pure (m.cv.name, Member.address m a (BlockShape.projection b m)) : Build _).run s = some (pair, f))
    (h : Logged log ds f) : TableEntry log ds b tag words refs m pair := by
  obtain ⟨a, last, step, done⟩ := build_bind_iff.mp built
  have eq : ((m.cv.name, Member.address m a (BlockShape.projection b m)), last) = (pair, f) :=
    Option.some.inj done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨_, fits, opened⟩ := member_absorb words step h
  exact ⟨rfl, fits, rfl, opened⟩

/-- The interface and its item, before the rows are assembled. -/
def ItemMade (log : J0.Log) (ds : Array Digest) (b : BlockShape) (scope : Addresses)
    (m : Member) (item : Ref) : Prop :=
  ∃ info, (∃ start finish, InfoRun log ds b scope m info start finish) ∧
    K.Slot.FamilyIds.Item.Opens log ⟨m.coords, digestAt ds info, digestAt ds item⟩

theorem item_of_run (wf : s.WellFormed)
    (built : (memberInfo b addresses m >>= fun info => object 59 m.fields [info]).run s =
      some (i, f)) (h : Logged log ds f) : ItemMade log ds b addresses m i := by
  obtain ⟨info, mid, made, emitted⟩ := build_bind_iff.mp built
  obtain ⟨after, _, opened⟩ := member_absorb [] emitted h
  exact ⟨info, ⟨s, mid, made, wf, after.restrict wf (preserves_memberInfo _ _ _ wf made).2, after⟩,
    opened⟩

/-- Assemble the rows from the three passes over the members. -/
theorem rows_of_passes {scope : Addresses} {block : Ref} {members : List Member}
    {relative table : Addresses} {items : List Ref}
    (inner : List.Forall₂ (TableEntry log ds b 60 [] []) members relative)
    (made : List.Forall₂ (ItemMade log ds b scope) members items)
    (outer : List.Forall₂ (TableEntry log ds b 54 addressFields [block]) members table) :
    ∃ rows : List MemberRow, rows.map MemberRow.member = members ∧
      rows.map MemberRow.inner = relative ∧ rows.map MemberRow.item = items ∧
      rows.map MemberRow.outer = table ∧ ∀ r ∈ rows, r.Opened log ds b scope block := by
  induction inner generalizing items table with
  | nil =>
    cases made
    cases outer
    exact ⟨[], rfl, rfl, rfl, rfl, by simp⟩
  | @cons m p ms ps first _ ih =>
    cases made with
    | cons second made =>
    cases outer with
    | cons third outer =>
    obtain ⟨rows, h1, h2, h3, h4, all⟩ := ih made outer
    obtain ⟨info, run, opens⟩ := second
    obtain ⟨n, rel⟩ := p
    rename_i q _
    obtain ⟨n', address⟩ := q
    obtain rfl : n = m.cv.name := first.name
    obtain rfl : n' = m.cv.name := third.name
    refine ⟨⟨m, rel, info, _, address⟩ :: rows, by rw [List.map_cons, h1],
      by rw [List.map_cons, h2]; rfl, by rw [List.map_cons, h3], by rw [List.map_cons, h4]; rfl, ?_⟩
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨first.fits, first.record, first.opened, run, opens, third.record, third.opened⟩
    · exact all r mem

end VLean.EndToEnd.Encoder
