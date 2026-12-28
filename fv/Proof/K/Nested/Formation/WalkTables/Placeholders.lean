import Proof.K.Nested.HeaderRest
import Proof.K.Nested.SealMembers.Header
import Proof.K.Nested.Tele.Sequences

/-! The canonical parameters of a header row.

`np-header-hdr` requests `NpFvarSeq(phs, 0)` on bus 206 and fixes the length of `phs`
to the number of parameters. `Header.hdr` does not list these two conditions, so they
are listed here for the same row. With the rules of bus 206 the array is con-leche's
`nestPhs` at the parameter count. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkTables
open Swirl Expressions
open LevelNorm (Member need eq)
open Judgment.Normal (Active record)
open Judgment.Application (Store)
open CoreSoundness (Names)
open Shift (readTerms)
open Header (hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The part of the header row which fixes `phs` 146. Its length is column 150. -/
def hdrPlaceholders : Member :=
  { hdr with
    zeros := [eq 0 150 (c 121)]
    reads := [record 0 5 146 7, need 0 206 [c 146, k 0]]
    splits := [] }

/-- The header row lists the canonical parameters, and bus 206 has its two rules. -/
def checkPlaceholders (key : OracleCircuit) : Bool :=
  (key.circuit.airs[242]?).any (Header.contains hdrPlaceholders) && Tele.checkFvarSeq key

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat}

theorem hdrPlaceholders_active (batch : Batch key params pvs heights traces events)
    (checked : (key.circuit.airs[242]?).any (Header.contains hdrPlaceholders) = true)
    (h : Header.Row key params pvs traces events hdr j r) : Active params events hdrPlaceholders r := by
  obtain ⟨a, at_⟩ := h.place
  rw [at_.1, Option.any_some] at checked
  simp only [Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := checked
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨h.active.live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

/-- The placeholder array of the header is the canonical parameter list. -/
theorem header_placeholders (store : Store key params pvs heights traces events d)
    (checked : checkPlaceholders key = true) (levels : Levels.checkAir key = true)
    (reader : d.readLevel = Levels.read traces) (names : Names)
    (h : Header.Row key params pvs traces events hdr j r) :
    readTerms names d traces (cell r.cur 146) = ConLeche.nestPhs (cell r.cur 121).val := by
  simp only [checkPlaceholders, Bool.and_eq_true] at checked
  have live := hdrPlaceholders_active store.batch checked.1 h
  have view := Arrays.view (b := .expr) (id := cell r.cur 146) (len := cell r.cur 150)
    store.batch store.arrays (live.record (bus := 5) (start := 146) (width := 7) (by decide))
  have count : cell r.cur 150 = cell r.cur 121 := live.column (rhs := c 121) (by decide)
  have size : (readTerms names d traces (cell r.cur 146)).length = (cell r.cur 121).val := by
    simpa [readTerms, Arrays.readArray, count] using view.length
  have read := Tele.npFvarSeq_nestPhs_of_request store checked.2 levels reader names
    (live.request (bus := 206) (message := [c 146, k 0]) (by decide))
  simp only [total] at read
  rwa [size] at read

end VLean.K.Nested.Formation.WalkTables
