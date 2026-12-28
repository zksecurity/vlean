import Proof.K.Family.Direct.Inventory
import Proof.K.Family.Direct.Constructors
import Proof.K.Judgment.Normal.Routing
import Proof.K.Judgment.Requests
import Proof.K.Point.Opening
import Proof.K.Spans

/-! What an active export row of a direct admission rule says: its
constraints hold, its requests are in the event list, its ranks descend, and
it ends one constructor loop. The former's export and the recursor's export
are two routes of the same row, and nothing here depends on the multiplicity
of either. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl
open Expressions hiding childDifference
open LevelNorm (on)
open Judgment.Normal (Active childDifference previous)
open JudgmentRouting (HasProvider)
open ExportCore (ActiveRow Route rowDigest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The export routes whose gate is the selector of the rule. -/
def IsRoute (t : Kind) (route : Route) : Prop := route.air = 213 ∧ route.gateCol = t.selector

/-- The former's export and the recursor's export. -/
def formerRoute : Kind → Route
  | .positive => ⟨213, 142, 45, 8, 451, 1, .chain 139 (.row 326) (.row 262) (.row 274) 334⟩
  | .prop => ⟨213, 225, 45, 8, 467, 2, .chain 222 (.row 329) (.row 265) (.row 277) 337⟩

def recursorRoute : Kind → Route
  | .positive => ⟨213, 156, 45, 48, 456, 1, .chain 153 (.row 394) (.row 213) (.row 360) 402⟩
  | .prop => ⟨213, 239, 45, 48, 472, 2, .chain 236 (.row 397) (.row 216) (.row 363) 405⟩

/-- These are all routes of the rule. -/
theorem routes_eq (t : Kind) :
    ExportCore.routes.filter (fun x => decide (x.air = 213 ∧ x.gateCol = t.selector)) =
      [formerRoute t, recursorRoute t] := by cases t <;> rfl

theorem listed_iff {t : Kind} {route : Route} :
    route ∈ ExportCore.routes ∧ IsRoute t route ↔ route = formerRoute t ∨ route = recursorRoute t := by
  have mem : route ∈ ExportCore.routes.filter
      (fun x => decide (x.air = 213 ∧ x.gateCol = t.selector)) ↔ _ := List.mem_filter
  rw [routes_eq] at mem
  simpa [IsRoute] using mem.symm

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {t : Kind} {route : Route} {a : Air} {r : Frame}

theorem matches_of_member (inventory : checkRows key = true) (member : a ∈ key.circuit.airs)
    (id : a.id = 213) (t : Kind) : (rule t).matches a = true ∧ publishes t a = true := by
  have at_air := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a member
  have both : matchesAir a = true := by simpa [id] using at_air
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp both t (by cases t <;> decide))

/-- An active export row satisfies the listed constraints and has made the
listed requests. -/
theorem active_of_row (inventory : checkRows key = true) (bounds : Range.LookupBounds events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute t route) : Active params events (rule t) r := by
  have ok := (matches_of_member inventory member (provider.airId.trans own.1) t).1
  have live := provider.live
  rw [own.2] at live
  exact ⟨live, fun mem => (row_total provider.accepted).1 _ ((rule t).zero_mem ok mem),
    fun mem => provider.included _ (L.row_emit provider.accepted ((rule t).read_mem ok mem)),
    fun mem gate => (Range.split_of_row bounds provider.accepted provider.included
      ((rule t).split_mem ok mem) gate).2⟩

/-- The row also emits each of its publications. -/
theorem publication_sent (inventory : checkRows key = true) (member : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events) (own : IsRoute t route)
    {it : Interaction} {mult : Nat} (listed : (it, mult) ∈ publications t) :
    emit params r it ∈ events := by
  have ok := List.all_eq_true.mp
    (matches_of_member inventory member (provider.airId.trans own.1) t).2 _ listed
  exact provider.included _ (L.row_emit provider.accepted
    (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1))

/-- A request for a stored record that names its identifier separately. -/
theorem record_sent (h : Active params events (rule t) r) {bus id start width : Nat}
    (mem : pinned t.selector bus id start width ∈ (rule t).reads) :
    ((bus, cell r.cur id :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [pinned, L.cols, List.map_cons, List.map_map, Function.comp_def, total] using
    h.request mem

/-- The values that the row shares with its constructor loop. -/
def site (t : Kind) (r : Frame) : Site where
  former := cell r.cur 8
  recursor := cell r.cur 48
  ctors := cell r.cur 32
  levels := cell r.cur 42
  recHead := cell r.cur 72
  major := cell r.cur (121 + t.early)
  prop := match t with
    | .positive => 0
    | .prop => 1
  hashK := match t with
    | .positive => 0
    | .prop => cell r.cur 207
  rules := cell r.cur 90
  result := cell r.cur (171 + t.early)
  recursive := cell r.cur (204 + t.early)
  spec := rowDigest r (205 + t.late)
  chain := rowDigest r (213 + t.late)
  universes := cell r.cur 10
  formerType := cell r.cur 11
  formerRest := L.cols r.cur 16 16
  arity := cell r.cur 50
  recursorType := cell r.cur 51
  recursorRest := L.cols r.cur 56 16
  last := cell r.cur 97

/-- The former and the recursor are read from the slot store without a value,
as public declarations whose last rank is the admission rank. -/
structure Slots (params : Array F) (events : List Event) (r : Frame) : Prop where
  former : ((7, L.cols r.cur 8 24), (1 : F)) ∈ events
  recursor : ((7, L.cols r.cur 48 24), (1 : F)) ∈ events
  formerKind : cell r.cur 9 = 4
  recursorKind : cell r.cur 49 = 6
  formerValue : cell r.cur 13 = 0
  recursorValue : cell r.cur 53 = 0
  formerRank : cell r.cur 15 = cell r.cur 97
  recursorRank : cell r.cur 55 = cell r.cur 97
  formerPublic : ((127, [cell r.cur 8, 0]), (1 : F)) ∈ events
  recursorPublic : ((127, [cell r.cur 48, 0]), (1 : F)) ∈ events

theorem slots_of_active (h : Active params events (rule t) r) : Slots params events r where
  former := h.record (bus := 7) (start := 8) (width := 24) (by cases t <;> decide)
  recursor := h.record (bus := 7) (start := 48) (width := 24) (by cases t <;> decide)
  formerKind := h.column (rhs := k 4) (by cases t <;> decide)
  recursorKind := h.column (rhs := k 6) (by cases t <;> decide)
  formerValue := h.poly (e := c 13) (by cases t <;> decide)
  recursorValue := h.poly (e := c 53) (by cases t <;> decide)
  formerRank := h.column (rhs := c 97) (by cases t <;> decide)
  recursorRank := h.column (rhs := c 97) (by cases t <;> decide)
  formerPublic := h.request (bus := 127) (message := [c 8, k 0]) (by cases t <;> decide)
  recursorPublic := h.request (bus := 127) (message := [c 48, k 0]) (by cases t <;> decide)

/-- The row makes the three requests that the loop premise is about. -/
theorem requested_of_active (h : Active params events (rule t) r) : (site t r).Requested events := by
  have slots := slots_of_active h
  refine ⟨?_, ⟨cell r.cur 12, cell r.cur 14, ?_⟩, ⟨cell r.cur 52, cell r.cur 54, ?_⟩⟩
  · have sent := h.request (bus := 51) (message := loopEnd t) (by cases t <;> decide)
    cases t <;> exact sent
  · have sent : ((7, [cell r.cur 8, cell r.cur 9, cell r.cur 10, cell r.cur 11, cell r.cur 12,
        cell r.cur 13, cell r.cur 14, cell r.cur 15] ++ L.cols r.cur 16 16), (1 : F)) ∈ events :=
      slots.former
    rw [slots.formerKind, slots.formerValue, slots.formerRank] at sent
    exact sent
  · have sent : ((7, [cell r.cur 48, cell r.cur 49, cell r.cur 50, cell r.cur 51, cell r.cur 52,
        cell r.cur 53, cell r.cur 54, cell r.cur 55] ++ L.cols r.cur 56 16), (1 : F)) ∈ events :=
      slots.recursor
    rw [slots.recursorKind, slots.recursorValue, slots.recursorRank] at sent
    exact sent

/-- The span is staged, there is a constructor, and the recursor's type is
checked before the last rank. -/
structure Ranks (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (t : Kind) (r : Frame) : Prop where
  positive : 0 < (cell r.cur 39).val
  staged : (cell r.cur 39).val < (cell r.cur 97).val
  bounded : (cell r.cur 97).val < 2 ^ 28
  checkBefore : (cell r.cur (163 + t.early)).val < (cell r.cur 97).val
  check : HasProvider key params pvs traces events 18
    [cell r.cur 51, cell r.cur 81, cell r.cur (163 + t.early)]

theorem ranks_of_active (spans : Spans.checkInventory key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (h : Active params events (rule t) r) : Ranks key params pvs traces events t r := by
  obtain ⟨positive, staged, bounded⟩ := Spans.staged_bounds batch spans
    (h.request (bus := 59) (message := [k 1, c 32, c 39, c 97]) (by cases t <;> decide))
  obtain ⟨childBound, check⟩ := routing.ranked (bus := 18)
    (pre := [cell r.cur 51, cell r.cur 81]) (by decide)
    (h.request (bus := 18) (message := [c 51, c 81, c (163 + t.early)]) (by cases t <;> decide))
  exact ⟨positive, staged, bounded,
    h.child_lt (parent := 97) (child := 163 + t.early) (lo := 164 + t.early) (hi := 165 + t.early)
      (by cases t <;> decide) (by cases t <;> decide) childBound, check⟩

/-- The two flags of the row: the recursor's K rule, which the row publishes
only when the flag is set, and the recursive flag of the loop, which is a bit. -/
theorem kMult_zero (h : Active params events (rule t) r) (off : (site t r).hashK = 0) :
    cell r.cur (t.firstMult + 4) = 0 := by
  have same := h.poly (e := t.kFlag -ₑ c (271 + t.late)) (by cases t <;> decide)
  have gated := h.zero (e := (c t.selector *ₑ (k 1 +ₑ c (271 + t.late) *ₑ k (-1))) *ₑ
    c (t.firstMult + 4)) (by cases t <;> decide)
  have live : cell r.cur t.selector = 1 := h.live
  have flag : total params r t.kFlag = 0 := by cases t <;> [rfl; exact off]
  simp only [total] at same gated
  rw [live] at gated
  rw [flag] at same
  grind

/-- A digest-wide equality of the row. -/
theorem digest_eq (h : Active params events (rule t) r) {left right : Nat}
    (mem : ∀ i < 8, LevelNorm.eq t.selector (left + i) (c (right + i)) ∈ (rule t).zeros) :
    Point.digest r left = Point.digest r right := by
  apply List.map_congr_left
  intro i hi
  exact h.column (rhs := c (right + i)) (mem i (List.mem_range.mp hi))

/-- The exported addresses are those stored at the two slots. -/
theorem former_address (h : Active params events (rule t) r) :
    Point.digest r (326 + t.late) = Point.digest r 24 := digest_eq h (by cases t <;> decide)

theorem recursor_address (h : Active params events (rule t) r) :
    Point.digest r (394 + t.late) = Point.digest r 64 := digest_eq h (by cases t <;> decide)

theorem recursor_name (h : Active params events (rule t) r) :
    Point.digest r 56 = Point.digest r (155 + t.early) := digest_eq h (by cases t <;> decide)

/-- Each route exports the address of the member whose slot it names. -/
theorem route_address (t : Kind) (r : Frame) :
    ((formerRoute t).entry params r).address = Point.digest r (326 + t.late) ∧
    ((recursorRoute t).entry params r).address = Point.digest r (394 + t.late) := by
  cases t <;> exact ⟨ExportCore.read_row params r _, ExportCore.read_row params r _⟩

end VLean.K.Family.Direct
