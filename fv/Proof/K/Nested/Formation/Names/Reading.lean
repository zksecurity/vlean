import Proof.K.Nested.Formation.Names.Slots
import Proof.K.Nested.SlotEquality
import Proof.EndToEnd.Readback.Pins.Name

/-! Names of digests and names of declaration indices.

The circuit hashes a suffix under a prefix digest and does not open the prefix.
A function from digests to names must therefore respect one hash step at the
name of an inductive type. The name reader of the encoder does this at each
digest that has a name. The public block takes a function from declaration
indices to names, which the slot records of the batch determine. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Names
open Swirl J0 Expressions
open EndToEnd.Encoder (ReadsName nameAt)
open Header (Tables)
open private read_string from Proof.EndToEnd.Readback.Pins.Name
open private codePoints from Proof.EndToEnd.Encoder.Term

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {d : Decoders} {T : Tables} {name : Digest → ConLeche.Name} {labels : Nat → ConLeche.Name}

/-- The function gives to each hash of a short string under `parent` the name of
`parent` with this string. -/
def Extends (log : Log) (name : Digest → ConLeche.Name) (parent : Digest) : Prop :=
  ∀ {s : String} {x}, s.toList.length ≤ 6 → Suffixed log parent s x → name x = (name parent).str s

/-- A digest that denotes a name also denotes its extensions. -/
theorem reads_suffixed (good : ¬Bad log) {parent x : Digest} {n : ConLeche.Name} {s : String}
    (short : s.toList.length ≤ 6) (read : ReadsName log parent n) (h : Suffixed log parent s x) :
    ReadsName log x (.str n s) := by
  refine read_string (inline := (s.toList.map fun x => ofNat x.toNat) ++
    List.replicate (6 - s.toList.length) 0) (count := ofNat s.toList.length) (tail := []) read
    (blocks_of_absorb good h) ?_
  have count : (ofNat s.toList.length).val = s.toList.length := by
    simp only [ofNat, Fin.val_ofNat]
    omega
  rw [count, List.flatten_nil, List.append_nil, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]
  simp only [codePoints, List.map_map, Function.comp_def]

/-- The reader of the encoder extends each digest that denotes a name. -/
theorem nameAt_extends (good : ¬Bad log) {parent : Digest} (named : ∃ n, ReadsName log parent n) :
    Extends log (nameAt log) parent := by
  intro s x short h
  obtain ⟨n, read⟩ := named
  rw [(reads_suffixed good short read h).eq, read.eq]

/-- The labels of the slots of the members and of the recursors are the names of
the name digests in their slot records. -/
structure Labels (events : List Event) (d : Decoders) (T : Tables) (name : Digest → ConLeche.Name)
    (labels : Nat → ConLeche.Name) : Prop where
  former : ∀ {m}, m ∈ T.members → ∀ {g}, SlotName events m.slot g → labels (d.slot m.slot) = name g
  recursor : ∀ {x}, x ∈ T.recs → ∀ {g}, SlotName events x.slot g → labels (d.slot x.slot) = name g

/-- The label of an index: the name in the record of the slot with this index. -/
noncomputable def slotLabels (events : List Event) (d : Decoders) (name : Digest → ConLeche.Name) (n : Nat) :
    ConLeche.Name := by
  classical
  exact if h : ∃ g slot, SlotName events slot g ∧ d.slot slot = n then name h.choose else .anonymous

/-- The slot labels are correct at each recorded slot, so they are also correct
for the constructors of the block. -/
theorem slotLabels_eq (batch : Batch key params pvs heights traces events) (slots : SlotEquality events d)
    {slot : F} {g : Digest} (at_ : SlotName events slot g) :
    slotLabels events d name (d.slot slot) = name g := by
  have found : ∃ g' slot', SlotName events slot' g' ∧ d.slot slot' = d.slot slot := ⟨_, _, at_, rfl⟩
  rw [slotLabels, dite_eq_left found]
  obtain ⟨slot', own, same⟩ := found.choose_spec
  obtain ⟨_, _, sent, _⟩ := id own
  cases slots sent same
  rw [own.unique batch at_]

theorem labels_of_slots (batch : Batch key params pvs heights traces events) (slots : SlotEquality events d) :
    Labels events d T name (slotLabels events d name) where
  former := fun _ _ at_ => slotLabels_eq batch slots at_
  recursor := fun _ _ at_ => slotLabels_eq batch slots at_

end VLean.K.Nested.Formation.Names
