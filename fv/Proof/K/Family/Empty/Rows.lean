import Proof.K.Family.Empty.Inventory
import Proof.K.Judgment.Normal.Routing
import Proof.K.Judgment.Requests
import Proof.K.Point.Opening
import Proof.K.Spans

/-! What an active empty-family export row says: its constraints hold, its
requests are in the event list, and its ranks descend. The former's export
and the recursor's export are two routes of the same row, and nothing here
depends on the multiplicity of either. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl Expressions
open LevelNorm (on)
open Judgment.Normal (Active childDifference previous)
open JudgmentRouting (HasProvider)
open ExportCore (ActiveRow Route)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The first and the last rank of the declaration's span. -/
def firstRank (r : Frame) : F := cell r.cur 32
def lastRank (r : Frame) : F := cell r.cur 68

/-- The two export routes whose gate is the empty rule's selector. -/
def IsRoute (route : Route) : Prop := route.air = 213 ∧ route.gateCol = 0

/-- The former's export and the recursor's export. -/
def formerRoute : Route := ⟨213, 60, 45, 8, 436, 0, .chain 57 (.row 320) (.row 256) (.row 268) 328⟩
def recursorRoute : Route := ⟨213, 74, 45, 35, 441, 0, .chain 71 (.row 388) (.row 215) (.row 354) 396⟩

/-- These are all routes of the rule. -/
theorem routes_eq :
    ExportCore.routes.filter (fun t => decide (t.air = 213 ∧ t.gateCol = 0)) =
      [formerRoute, recursorRoute] := rfl

theorem listed_iff {route : Route} :
    route ∈ ExportCore.routes ∧ IsRoute route ↔ route = formerRoute ∨ route = recursorRoute := by
  have mem : route ∈ ExportCore.routes.filter (fun t => decide (t.air = 213 ∧ t.gateCol = 0)) ↔ _ :=
    List.mem_filter
  rw [routes_eq] at mem
  simpa [IsRoute] using mem.symm

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {route : Route} {a : Air} {r : Frame}

theorem matches_of_member (inventory : checkInventory key = true) (member : a ∈ key.circuit.airs)
    (id : a.id = 213) : matchesAir a = true := by
  have at_air := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a member
  simpa [id] using at_air

/-- An active export row satisfies the listed constraints and has made the
listed requests. -/
theorem active_of_row (inventory : checkInventory key = true) (bounds : Range.LookupBounds events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute route) : Active params events rule r := by
  have ok := (Bool.and_eq_true_iff.mp
    (matches_of_member inventory member (provider.airId.trans own.1))).1
  have live := provider.live
  rw [own.2] at live
  exact ⟨live, fun mem => (row_total provider.accepted).1 _ (rule.zero_mem ok mem),
    fun mem => provider.included _ (L.row_emit provider.accepted (rule.read_mem ok mem)),
    fun mem gate => (Range.split_of_row bounds provider.accepted provider.included
      (rule.split_mem ok mem) gate).2⟩

/-- The row also emits each of its publications. -/
theorem publication_sent (inventory : checkInventory key = true) (member : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events) (own : IsRoute route)
    {it : Interaction} {mult : Nat} (listed : (it, mult) ∈ publications) :
    emit params r it ∈ events := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (matches_of_member inventory member (provider.airId.trans own.1))).2 _ listed
  exact provider.included _ (L.row_emit provider.accepted
    (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).1))

/-- A request for a stored record that names its identifier separately. -/
theorem record_sent (h : Active params events rule r) {bus id start width : Nat}
    (mem : pinned bus id start width ∈ rule.reads) :
    ((bus, cell r.cur id :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [pinned, L.cols, List.map_cons, List.map_map, Function.comp_def, total] using
    h.request mem

/-- The former and the recursor are read from the slot store without a value,
as public declarations whose last rank is the admission rank. -/
structure Slots (params : Array F) (events : List Event) (r : Frame) : Prop where
  former : ((7, L.cols r.cur 8 24), (1 : F)) ∈ events
  recursor : ((7, L.cols r.cur 35 24), (1 : F)) ∈ events
  formerKind : cell r.cur 9 = 4
  recursorKind : cell r.cur 36 = 6
  arity : cell r.cur 37 = 1 + cell r.cur 10
  formerValue : cell r.cur 13 = 0
  recursorValue : cell r.cur 40 = 0
  formerRank : cell r.cur 15 = lastRank r
  recursorRank : cell r.cur 42 = lastRank r
  formerPublic : ((127, [cell r.cur 8, 0]), (1 : F)) ∈ events
  recursorPublic : ((127, [cell r.cur 35, 0]), (1 : F)) ∈ events

theorem slots_of_active (h : Active params events rule r) : Slots params events r where
  former := h.record (bus := 7) (start := 8) (width := 24) (by decide)
  recursor := h.record (bus := 7) (start := 35) (width := 24) (by decide)
  formerKind := h.column (rhs := k 4) (by decide)
  recursorKind := h.column (rhs := k 6) (by decide)
  arity := h.column (rhs := k 1 +ₑ c 10) (by decide)
  formerValue := h.poly (e := c 13) (by decide)
  recursorValue := h.poly (e := c 40) (by decide)
  formerRank := h.column (rhs := c 68) (by decide)
  recursorRank := h.column (rhs := c 68) (by decide)
  formerPublic := h.request (bus := 127) (message := [c 8, k 0]) (by decide)
  recursorPublic := h.request (bus := 127) (message := [c 35, k 0]) (by decide)

/-- The span is staged, and the one judgment is checked before the last rank. -/
structure Ranks (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (r : Frame) : Prop where
  positive : 0 < (firstRank r).val
  staged : (firstRank r).val < (lastRank r).val
  bounded : (lastRank r).val < 2 ^ 28
  checkBefore : (cell r.cur 132).val < (lastRank r).val
  check : HasProvider key params pvs traces events 18 [cell r.cur 38, cell r.cur 59, cell r.cur 132]

theorem ranks_of_active (spans : Spans.checkInventory key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (h : Active params events rule r) : Ranks key params pvs traces events r := by
  obtain ⟨positive, staged, bounded⟩ := Spans.staged_bounds batch spans
    (h.request (bus := 59) (message := [k 1, k 0, c 32, c 68]) (by decide))
  obtain ⟨childBound, check⟩ := routing.ranked (bus := 18)
    (pre := [cell r.cur 38, cell r.cur 59]) (by decide)
    (h.request (bus := 18) (message := [c 38, c 59, c 132]) (by decide))
  exact ⟨positive, staged, bounded, h.child_lt (parent := 68) (child := 132) (lo := 133) (hi := 134)
    (by decide) (by decide) childBound, check⟩

/-- The row provides no `RecK` record. -/
theorem no_recK (h : Active params events rule r) : cell r.cur 433 = 0 := by
  have off : total params r (k 0 -ₑ c 265) = 0 := h.poly (by decide)
  have gated := h.zero (e := (c 0 *ₑ (k 1 +ₑ c 265 *ₑ k (-1))) *ₑ c 433) (by decide)
  have live : cell r.cur 0 = 1 := h.live
  simp only [total] at off gated
  rw [live] at gated
  grind

/-- A digest-wide equality of the row. -/
theorem digest_eq (h : Active params events rule r) {left right : Nat}
    (mem : ∀ i < 8, LevelNorm.eq 0 (left + i) (c (right + i)) ∈ rule.zeros) :
    Point.digest r left = Point.digest r right := by
  apply List.map_congr_left
  intro i hi
  exact h.column (rhs := c (right + i)) (mem i (List.mem_range.mp hi))

/-- The exported addresses are those stored at the two slots. -/
theorem former_address (h : Active params events rule r) :
    Point.digest r 320 = Point.digest r 24 := digest_eq h (by decide)

theorem recursor_address (h : Active params events rule r) :
    Point.digest r 388 = Point.digest r 51 := digest_eq h (by decide)

theorem recursor_name (h : Active params events rule r) :
    Point.digest r 43 = Point.digest r 124 := digest_eq h (by decide)

/-- Each route exports the address of the member whose slot it names. -/
theorem route_address (route : Route) (r : Frame) :
    (route = formerRoute → (route.entry params r).address = Point.digest r 320) ∧
    (route = recursorRoute → (route.entry params r).address = Point.digest r 388) := by
  constructor <;> rintro rfl <;> exact ExportCore.read_row params r _

end VLean.K.Family.Empty
