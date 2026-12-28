import Proof.K.Family.Decoded.Block
import Proof.K.Family.Direct.Commitment
import Proof.K.Nested.Formation.Names.Reading

/-! The recursor names of an ordinary staged block.

An `adm-family` row hashes the string `rec` under the name digest of its
inductive type, and equates the result with the name digest in the slot record
of its recursor. The inventories of the seal and of the member rule do not list
these registers, so they are checked here.

Rust: `rec_name` in `Rule::family_admission` of
`crates/vlean-circuit/src/rule/family.rs`. -/

set_option autoImplicit false
namespace VLean.K.Family.Location
open Swirl J0 Expressions ExportCore
open Nested.Formation.Names (SlotName Suffixed Extends rec_header nameAt_extends slotLabels slotLabels_eq)
open EndToEnd.Encoder (ReadsName nameAt)
open Decoded (block member entry_of_member)
open Seal (Row)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8} {d : Decoders} {j : Nat} {es : List Seal.Entry}
  {name : Digest → ConLeche.Name} {labels : Nat → ConLeche.Name}

/-! ### The registers -/

/-- The hash of `rec` under the name 37 of the inductive type, with the setup
state 12 after the header of the string. -/
def appendStep : Interaction := Direct.setupStep (c 0) 12 (Direct.cols 37) 480

/-- The hash 480 is the name 241 in the slot record of the recursor. -/
def appends (a : Air) : Bool :=
  a.interactions.contains appendStep && Address.tied a (c 0) (Limbs.row 241).exprs (Limbs.row 480).exprs

def checkNames (key : OracleCircuit) : Bool := (key.circuit.airs[212]?).any appends

/-! ### The digests -/

/-- The recursor of a member row has the name digest that extends the name
digest of its inductive type by `rec`. -/
theorem names_of_member (batch : Batch key params pvs heights traces events)
    (checked : checkNames key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (row : Row key params pvs traces events Seal.member j r) :
    ∃ former recursor, SlotName events (cell r.cur 29) former ∧ SlotName events (cell r.cur 233) recursor ∧
      Suffixed log former "rec" recursor := by
  obtain ⟨a, at_⟩ := row.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have airAt : key.circuit.airs[212]? = some a := at_.1
  have shape : appends a = true := by simpa only [checkNames, airAt, Option.any_some] using checked
  simp only [appends, Bool.and_eq_true, List.contains_iff_mem] at shape
  have hashed := Direct.open_setup (Direct.headers_of_replay replay).recName compress rfl
    (show total params r (c 0) = 1 from row.active.live) (included _ (L.row_emit accepted shape.1))
  have copy := GroupedExport.Nested.tied_digest shape.2 accepted row.active.live
  have parent : (Direct.cols 37).map (total params r) = rowDigest r 37 := by
    simp [Direct.cols, rowDigest, total]
  rw [parent, ← copy] at hashed
  exact ⟨_, _, ⟨_, _, row.active.record (bus := 7) (start := 29) (width := 24) (by decide), rfl⟩,
    ⟨_, _, row.active.record (bus := 7) (start := 233) (width := 24) (by decide), rfl⟩,
    by rw [Suffixed, rec_header]; exact hashed⟩

/-! ### The names of the decoded block -/

/-- The labels of the types and of the recursors of the block are the names of
the name digests in their slot records. -/
structure Labels (events : List Event) (d : Decoders) (es : List Seal.Entry) (name : Digest → ConLeche.Name)
    (labels : Nat → ConLeche.Name) : Prop where
  former : ∀ {e}, e ∈ es → ∀ {g}, SlotName events (cell e.row.2.cur 29) g →
    labels (d.slot (cell e.row.2.cur 29)) = name g
  recursor : ∀ {e}, e ∈ es → ∀ {g}, SlotName events (cell e.row.2.cur 233) g →
    labels (d.slot (cell e.row.2.cur 233)) = name g

/-- The labels that the slot records determine. -/
theorem labels_of_slots (batch : Batch key params pvs heights traces events)
    (slots : Nested.SlotEquality events d) : Labels events d es name (slotLabels events d name) :=
  ⟨fun _ _ at_ => slotLabels_eq batch slots at_, fun _ _ at_ => slotLabels_eq batch slots at_⟩

/-- **The recursor names.** Each member of the decoded block has the recursor
`T.rec` for its own type `T`, for each function from digests to names that
respects the suffix at the names of the types. -/
theorem recursor_names (batch : Batch key params pvs heights traces events)
    (checked : checkNames key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (rows : Seal.Rows key params pvs traces events r es)
    (suffixes : ∀ e ∈ es, ∀ {g}, SlotName events (cell e.row.2.cur 29) g → Extends log name g)
    (labeled : Labels events d es name labels) :
    ∀ m ∈ (block d traces labels r es).members, m.recursor.name = .str m.former.name "rec" := by
  intro m mem
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨e, at_, rfl⟩ := entry_of_member found
  have inside := List.mem_of_getElem? at_
  obtain ⟨former, recursor, own, own', hashed⟩ :=
    names_of_member batch checked replay compress (rows.entry at_).1
  change labels (d.slot (cell e.row.2.cur 233)) = .str (labels (d.slot (cell e.row.2.cur 29))) "rec"
  rw [labeled.former inside own, labeled.recursor inside own', suffixes e inside own (by decide) hashed]

/-- The same with the name reader of the encoder. The one premise on names is
that the name digests of the types denote names. -/
theorem recursor_names_of_named (batch : Batch key params pvs heights traces events)
    (checked : checkNames key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (rows : Seal.Rows key params pvs traces events r es)
    (named : ∀ e ∈ es, ∀ {g}, SlotName events (cell e.row.2.cur 29) g → ∃ n, ReadsName log g n)
    (labeled : Labels events d es (nameAt log) labels) :
    ∀ m ∈ (block d traces labels r es).members, m.recursor.name = .str m.former.name "rec" :=
  recursor_names batch checked replay compress rows
    (fun e mem _ at_ => nameAt_extends good (named e mem at_)) labeled

end VLean.K.Family.Location
