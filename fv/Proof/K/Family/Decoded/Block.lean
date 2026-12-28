import Proof.K.Family.Seal
import Proof.K.Family.Member

/-! The block that an active seal decodes to. The members are the member rows
of the seal in order, and the constructors of a member are the rows of its
chain in order. Slots, types and computation rules are read from the rows.
Declared names are not in the rows, so they are an argument.

Each member row is also the row that the member rule interprets, and its
columns are the data of this block and of its own member. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Nested.Header (constantOf)
open Seal (Row valuesAt memberContext sealContext)
open Member (Support ReadsBlockData ReadsMemberData)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry} {i j : Nat}

/-! ### The decoded block -/

section Definitions
variable (d : Decoders) (traces : List (Option Trace)) (labels : Nat → ConLeche.Name)

/-- The constructor of a `family-ctor` row: its slot 166 with the type 169,
the number of fields 117 and the computation rule 368. -/
noncomputable def constructor (k : Frame) : Constructor :=
  { constantOf d traces labels (cell k.cur 166) (cell k.cur 169) with
    numFields := (cell k.cur 117).val
    rhs := readExpr d traces (cell k.cur 368) }

/-- The member of an `adm-family` row: the slot 29 of the type and the slot
233 of the recursor, the indices 110 and the K flag 86. -/
noncomputable def member (e : Seal.Entry) : Families.Member where
  former := constantOf d traces labels (cell e.row.2.cur 29) (cell e.row.2.cur 32)
  numIndices := (Arrays.readArray d traces (cell e.row.2.cur 110)).length
  ctors := e.ctors.map fun k => constructor d traces labels k.2
  recursor := constantOf d traces labels (cell e.row.2.cur 233) (cell e.row.2.cur 236)
  isK := decide (cell e.row.2.cur 86 = 1)

/-- The block of the seal `r` with the rows `es`: the universe array 84, the
parameters 53, the recursive flag 120 and the elimination flag 36. -/
noncomputable def block (r : Frame) (es : List Seal.Entry) : Block where
  numUniverses := (d.readLevels (cell r.cur 84)).length
  numParams := (Arrays.readArray d traces (cell r.cur 53)).length
  members := es.map (member d traces labels)
  recursive := decide (cell r.cur 120 = 1)
  large := decide (cell r.cur 36 = 1)

end Definitions

/-! ### The shared context -/

/-- The columns of the block's context in the seal `r` and in a member row `m`. -/
structure Shared (r m : Frame) : Prop where
  types : cell m.cur 22 = cell r.cur 19
  recursors : cell m.cur 296 = cell r.cur 77
  params : cell m.cur 219 = cell r.cur 53
  universes : cell m.cur 348 = cell r.cur 84
  prefixVars : cell m.cur 226 = cell r.cur 60
  motives : cell m.cur 202 = cell r.cur 46
  minors : cell m.cur 159 = cell r.cur 39
  level : cell m.cur 117 = cell r.cur 29
  large : cell m.cur 124 = cell r.cur 36
  first : cell m.cur 76 = cell r.cur 26
  ready : cell m.cur 257 = cell r.cur 74
  rank : cell m.cur 372 = cell r.cur 90

theorem shared {m : Frame} (same : valuesAt m memberContext = valuesAt r sealContext) : Shared r m := by
  have at_ (n : Nat) := congrArg (fun l : List F => l[n]?) same
  exact ⟨Option.some.inj (at_ 0), Option.some.inj (at_ 1), Option.some.inj (at_ 2),
    Option.some.inj (at_ 3), Option.some.inj (at_ 4), Option.some.inj (at_ 5), Option.some.inj (at_ 6),
    Option.some.inj (at_ 7), Option.some.inj (at_ 8), Option.some.inj (at_ 10), Option.some.inj (at_ 11),
    Option.some.inj (at_ 12)⟩

/-! ### One row, two inventories -/

/-- A member row of the seal's inventory is an active row of the member rule,
which lists other constraints and requests of the same selector. -/
theorem active (checked : Member.checkInventory key = true)
    (batch : Batch key params pvs heights traces events) {m : Frame}
    (row : Row key params pvs traces events Seal.member j m) : Active params events Member.member m := by
  obtain ⟨a, at_⟩ := row.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact Member.active_of_row checked at_.1 batch.bounds accepted included row.active.live

/-! ### What each member row reads -/

/-- The context of the row of member `i`. -/
theorem shared_at (rows : Seal.Rows key params pvs traces events r es) (at_ : es[i]? = some e) :
    Shared r e.row.2 :=
  shared (rows.entry at_).2.2

/-- The array of types of the seal lists the types of the decoded block. -/
theorem reads_types (sealed : Seal.Block key params pvs d traces events r es) :
    Tele.ReadsBlock d traces (cell r.cur 19) (block d traces labels r es) := by
  rw [Tele.ReadsBlock, sealed.lists.former_terms, block, List.map_map]
  rfl

/-- The row of every member carries the data of the decoded block. -/
theorem reads_block (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    ReadsBlockData d traces e.row.2 (block d traces labels r es) := by
  have same := shared_at sealed.rows at_
  exact ⟨same.types ▸ reads_types sealed, by rw [same.universes]; rfl, by rw [same.params]; rfl,
    by rw [same.large]; rfl⟩

theorem member_at (at_ : es[i]? = some e) :
    (block d traces labels r es).members[i]? = some (member d traces labels e) := by
  simp [block, at_]

/-- A member of the decoded block comes from its row. -/
theorem entry_of_member {m : Families.Member}
    (at_ : (block d traces labels r es).members[i]? = some m) :
    ∃ e, es[i]? = some e ∧ m = member d traces labels e := by
  simp only [block, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨e, at_, rfl⟩ := at_
  exact ⟨e, at_, rfl⟩

/-- The row of every member carries the data of its own member. -/
theorem reads_member (rows : Seal.Rows key params pvs traces events r es) (at_ : es[i]? = some e) :
    ReadsMemberData d traces e.row.2 (block d traces labels r es) (member d traces labels e) :=
  ⟨by rw [(rows.entry at_).2.1]; exact member_at at_, rfl, rfl, rfl, rfl⟩

end VLean.K.Family.Decoded
