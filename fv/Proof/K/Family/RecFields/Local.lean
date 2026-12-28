import Proof.K.Family.RecFields.Members
import Proof.K.Family.RecData.Producer
import Proof.K.Nested.HeaderRest.Facts

/-! The interface at the address of a recursor that the batch declares.

Every row that declares a recursor gives its counts and its K flag to the
interface root, whether or not it provides RecData or RecK. The counts of a
nested block are the numbers of classes and of minor premises in its header,
and not the numbers of recursors and rules. The declaration row makes their
sum with the parameters equal to the prefix. All counts are 28-bit numbers, so
the prefix is the sum of the three numbers. -/

set_option autoImplicit false
namespace VLean.K.Family.RecFields
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Nested.Header (RowAt)
open Slot.FamilyIds (Exposes)
open RecData (Provider Source RecHeader siteMatches checkSites)
open private columns_of_live holds from Proof.K.Family.RecData.Inventory

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {arena : Nat → Vector F 8} {p : Provider}

/-! ### Bounds of the counts -/

/-- The static checks that bound the counts of a declaration row. -/
structure Bounds (key : OracleCircuit) : Prop where
  blocks : RecData.Checks key
  arrays : Arrays.checkInventory key = true
  header : Nested.HeaderRest.checkInventory key = true

/-- The three counts before the first index are 28-bit numbers. -/
structure Small (params : Array F) (r : Frame) (p : Provider) : Prop where
  numParams : (total params r p.numParams).val < 2 ^ 28
  numMotives : (total params r p.numMotives).val < 2 ^ 28
  numMinors : (total params r p.numMinors).val < 2 ^ 28

/-- The prefix is the sum of the three counts as natural numbers. -/
theorem Small.prefix_val (small : Small params r p) (columns : p.Columns params r) :
    (total params r p.recPrefix).val = (total params r p.numParams).val +
      (total params r p.numMotives).val + (total params r p.numMinors).val := by
  have := small.numParams
  have := small.numMotives
  have := small.numMinors
  rw [columns.recPrefix, Fin.val_add, Fin.val_add]
  omega

section
variable (batch : Batch key params pvs heights traces events) (bounds : Bounds key)
include batch bounds

private theorem array_small {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : Judgment.Normal.record m.selector 5 start 7 ∈ m.reads) : (cell r.cur (start + 4)).val < 2 ^ 28 :=
  (Arrays.view (b := .expr) (id := cell r.cur start) (len := cell r.cur (start + 4)) batch bounds.arrays
    (live.record mem)).bound

/-- The parameter, class and minor counts that a row of AIR 242 reads. -/
private theorem scalars_small {b f x2 x3 np x5 x6 x7 x8 x9 classes minors : F} {rest : List F}
    (sent : ((222, [b, f, x2, x3, np, x5, x6, x7, x8, x9, classes, minors] ++ rest), (1 : F)) ∈ events) :
    np.val < 2 ^ 28 ∧ classes.val < 2 ^ 28 ∧ minors.val < 2 ^ 28 := by
  have base := Nested.HeaderRest.base_check bounds.header
  obtain ⟨j, g, _, row, rfl, rfl, _⟩ := Nested.Header.tables_of_read batch base sent
  have same := Nested.Header.header_read batch base row sent rfl
  simp only [Nested.Header.hdr, Nested.Header.member, List.map_cons, List.map_nil, total,
    List.cons.injEq] at same
  obtain ⟨-, -, -, -, rfl, -, -, -, -, -, rfl, rfl, -⟩ := same
  have live := (Nested.HeaderRest.genHdr_row batch bounds.header row).active
  exact ⟨live.natBound (col := 121) (by decide), live.natBound (col := 115) (by decide),
    live.natBound (col := 118) (by decide)⟩

theorem small_of_source (here : p ≠ .imported) (source : Source key params pvs traces events p a r out) :
    Small params r p := by
  have live := source.columns.live
  cases p
  case imported => exact absurd rfl here
  case ordinary =>
    obtain ⟨j, place⟩ := source.place
    have row : Seal.Row key params pvs traces events Seal.member j r :=
      Seal.row_of_selected batch bounds.blocks.sealing (by simp [Seal.rows]) place live
    exact ⟨array_small batch bounds (Decoded.active bounds.blocks.member batch row) (start := 219) (by decide),
      array_small batch bounds row.active (start := 22) (by decide),
      array_small batch bounds row.active (start := 159) (by decide)⟩
  case empty => exact ⟨show (0 : F).val < _ by decide, show (1 : F).val < _ by decide, show (0 : F).val < _ by decide⟩
  case positive =>
    have active : Active params events (Direct.rule .positive) r :=
      Direct.active_of_row bounds.blocks.direct batch.bounds source.member (source.active here) ⟨rfl, rfl⟩
    exact ⟨show (0 : F).val < _ by decide, show (1 : F).val < _ by decide,
      array_small batch bounds active (start := 32) (by decide)⟩
  case prop =>
    have active : Active params events (Direct.rule .prop) r :=
      Direct.active_of_row bounds.blocks.direct batch.bounds source.member (source.active here) ⟨rfl, rfl⟩
    exact ⟨show (0 : F).val < _ by decide, show (1 : F).val < _ by decide,
      array_small batch bounds active (start := 32) (by decide)⟩
  case original =>
    have live : Active params events Nested.Publication.publishType r :=
      Nested.Publication.publisher_active batch bounds.blocks.nested (by simp [Nested.Publication.publishers])
        source.member source.airId source.accepted source.included live
    obtain ⟨h1, h2, h3⟩ := scalars_small batch bounds (rest := [_, _, _, _, _, _]) (live.request (bus := 222)
      (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148,
        c 154, c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide)))
    exact ⟨h1, h2, h3⟩
  case auxiliary =>
    have live : Active params events Nested.Publication.publishAux r :=
      Nested.Publication.publisher_active batch bounds.blocks.nested (by simp [Nested.Publication.publishers])
        source.member source.airId source.accepted source.included live
    obtain ⟨h1, h2, h3⟩ := scalars_small batch bounds (rest := [_, _, _, _, _, _]) (live.request (bus := 222)
      (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137,
        c 143, c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide)))
    exact ⟨h1, h2, h3⟩

end

/-! ### Declaration rows -/

/-- The address opens to an interface with the counts and the K flag of the
row, and the prefix of the row is the sum of its counts. -/
def Exposed (log : Log) (params : Array F) (traces : List (Option Trace)) (r : Frame) (p : Provider) : Prop :=
  (∃ info, Exposes log (Address.read traces (cell r.cur p.slot)) info ∧
    RecHeader log info (total params r p.numParams) (total params r p.numIndices)
      (total params r p.numMotives) (total params r p.numMinors) (total params r p.isK)) ∧
  (total params r p.recPrefix).val = (total params r p.numParams).val +
    (total params r p.numMotives).val + (total params r p.numMinors).val

section
variable (batch : Batch key params pvs heights traces events) (members : Members key) (bounds : Bounds key)
  (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) (good : ¬Bad log)
include batch members bounds replay compress good

/-- A selected row of a local site declares its recursor with its columns. -/
theorem exposed_of_source (here : p ≠ .imported) (source : Source key params pvs traces events p a r out) :
    Exposed log params traces r p := by
  refine ⟨?_, (small_of_source batch bounds here source).prefix_val source.columns⟩
  obtain ⟨q, among, air, gate, slot, recs, u, count, fields⟩ := place_of_provider here
  obtain ⟨j, place⟩ := source.place
  have contents := members.inventory
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at contents
  have content := contents.2.2 q among
  rw [air, place.1, Option.any_some] at content
  have row : Seal.Row key params pvs traces events q.rule j r :=
    Slot.FamilyIds.row_of_contains batch (m := q.rule) (show RowAt key pvs traces q.air j a r from air ▸ place)
      content (show cell r.cur q.gate = 1 from gate ▸ source.columns.live)
  rw [← slot]
  exact place_exposes batch members replay compress good among recs row
    (u := total params r u) (count := total params r count) (by rw [fields]; rfl)

/-- **Every declaration.** A live declaration row of a local recursor has this
property for its columns. Nothing is assumed about the multiplicities of its
RecData and RecK messages, which may be zero. -/
theorem exposed_of_row (sites : checkSites key = true) (here : p ≠ .imported) {j : Nat}
    (place : RowAt key pvs traces p.air j a r) (live : cell r.cur p.gate = 1) :
    Exposed log params traces r p := by
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  have airId : a.id = p.air := (HeightLimit.covers_at cover place.1).1
  have site := List.all_eq_true.mp (List.all_eq_true.mp sites a (List.mem_of_getElem? place.1)) p p.mem_all
  simp only [airId, bne_self_eq_false, Bool.false_or] at site
  have fits := Bool.and_eq_true_iff.mp site
  exact exposed_of_source batch members bounds replay compress good here
    ⟨⟨j, place⟩, airId, accepted, included, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp fits.1).2,
      columns_of_live (holds fits.2 (row_total accepted).1) live⟩

end

end VLean.K.Family.RecFields
