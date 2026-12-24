import Proof.K.Shape.Inventory
import Proof.K.Expressions.Rows

/-! A unit request on the Shape bus is served by a selected row of AIR 236,
and the polynomials of the selected member decide the branch of the guard.

The bus carries no rank and has no boundary contribution, so a positive
unit event needs a local contribution whose count is neither zero nor one.
Every request count on the bus is a bit, which leaves the two provider
registers of AIR 236. A nonzero provider count forces the selector of its
member, and the selector enables the member's polynomials and requests. -/

set_option autoImplicit false
namespace VLean.K.Shape

open Swirl
open Expressions (Batch)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A row of AIR 236 on which member `m` is selected and provides the
guard of `x`. The row satisfies the member's polynomials and all of the
member's requests are events of the evaluation. -/
structure Selected (m : Member) (params : Array F) (r : Frame) (events : List Event)
    (x : F) : Prop where
  live : cell r.cur m.selector = 1
  subject : cell r.cur m.subject = x
  zero : ∀ poly ∈ m.zeros, total params r poly = 0
  send : ∀ it ∈ m.requests, emit params r it ∈ events

/-- Every unit request on the Shape bus has a selected provider row in the
same evaluation. -/
theorem selected_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) {x : F}
    (sent : ((bus, [x]), (1 : F)) ∈ events) :
    ∃ (m : Member) (r : Frame), Selected m params r events x := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation) boundaryBus
      (by decide : bus ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation matched
  have onBus : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd eq
  have zeros := (row_total accepted).1
  rcases interaction_of_inventory inventory (List.mem_of_getElem? airAt) registered onBus with
    bit | ⟨id, m, rfl⟩
  · have value := Range.requestCountBit_sound bit zeros
    rw [countEq] at value
    exact (value.elim notZero notOne).elim
  · have atAir : index = air := (HeightLimit.covers_at cover airAt).1.symm.trans id
    subst index
    obtain ⟨zeroMem, requestMem, inactive⟩ := member_of_inventory m inventory airAt
    have nonzero : cell (frameAt trace pv j).cur m.multiplicity ≠ 0 := by
      intro h
      change -cell (frameAt trace pv j).cur m.multiplicity = count at countEq
      rw [h] at countEq
      exact notZero countEq.symm
    have off := zeros _ inactive
    simp only [Member.inactive, total] at off
    have live : cell (frameAt trace pv j).cur m.selector = 1 := by
      have gate := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero
      grind
    obtain ⟨actual, acceptedAgain, included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same : actual = out := Option.some.inj (acceptedAgain.symm.trans accepted)
    subst actual
    have message : [cell (frameAt trace pv j).cur m.subject] = [x] :=
      congrArg (fun e : Event => e.1.2) eq
    exact ⟨m, frameAt trace pv j, live, List.head_eq_of_cons_eq message,
      fun poly mem => zeros _ (zeroMem poly mem),
      fun it mem => included _ (L.row_emit accepted (requestMem it mem))⟩

section Row

variable {m : Member} {params : Array F} {r : Frame} {events : List Event} {x : F}

/-- A polynomial under the selector vanishes on a selected row. -/
theorem Selected.gated (h : Selected m params r events x) {poly : Swirl.Expr}
    (mem : c m.selector *ₑ poly ∈ m.zeros) : total params r poly = 0 := by
  have z := h.zero _ mem
  simpa only [total, h.live, Fin.one_mul] using z

/-- The indicator of `Spec::is_zero` is one when the value vanishes and
zero otherwise. -/
theorem Selected.indicator (h : Selected m params r events x) {value : Swirl.Expr}
    {bit inverse : Nat} (mem : ∀ e ∈ isZero m.selector value bit inverse, e ∈ m.zeros) :
    (total params r value = 0 ∧ cell r.cur bit = 1) ∨
      (total params r value ≠ 0 ∧ cell r.cur bit = 0) := by
  have product := h.gated (poly := value *ₑ c bit) (mem _ (by simp [isZero]))
  have inverted := h.gated (poly := value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))
    (mem _ (by simp [isZero]))
  simp only [total] at product inverted
  by_cases zero : total params r value = 0
  · refine .inl ⟨zero, ?_⟩
    rw [zero] at inverted
    grind
  · exact .inr ⟨zero, ((babyBear_mul_eq_zero _ _).mp product).resolve_left zero⟩

/-- A request of the member is a unit event. -/
theorem Selected.requestAt (h : Selected m params r events x) {bus : Nat}
    {message : List Swirl.Expr} (mem : request bus message m.selector ∈ m.requests) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  simpa only [emit, request, total, h.live] using h.send _ mem

/-- A record request of the member is a unit event over consecutive columns. -/
theorem Selected.recordAt (h : Selected m params r events x) {bus start width : Nat}
    (mem : record bus start width m.selector ∈ m.requests) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [record, List.map_map, Function.comp_def, total, L.cols] using h.requestAt mem

/-- The Spine request relates the subject, the head and the arguments. -/
theorem Selected.spine (h : Selected m params r events x) :
    ((15, [x, cell r.cur m.head, cell r.cur Member.args]), (1 : F)) ∈ events := by
  have sent := h.requestAt (bus := 15) (message := [c m.subject, c m.head, c Member.args])
    (by cases m <;> decide)
  simpa only [List.map_cons, List.map_nil, total, h.subject] using sent

/-- The nine columns of the head's expression record. -/
theorem Selected.headRecord (h : Selected m params r events x) :
    ((3, [cell r.cur m.head, cell r.cur (m.head + 1), cell r.cur (m.head + 2),
      cell r.cur (m.head + 3), cell r.cur (m.head + 4), cell r.cur (m.head + 5),
      cell r.cur (m.head + 6), cell r.cur (m.head + 7), cell r.cur (m.head + 8)]), (1 : F)) ∈
      events :=
  h.recordAt (bus := 3) (start := m.head) (width := 9) (by cases m <;> decide)

/-- The seven columns of the array record of the arguments. -/
theorem Selected.argsRecord (h : Selected m params r events x) :
    ((5, [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur Member.length,
      cell r.cur 7, cell r.cur 8]), (1 : F)) ∈ events :=
  h.recordAt (bus := 5) (start := Member.args) (width := 7) (by cases m <;> decide)

end Row

section Const

variable {params : Array F} {r : Frame} {events : List Event} {x : F}

/-- The NatOp record of the head constant's slot. -/
theorem Selected.natOp (h : Selected .const params r events x) :
    ((147, [cell r.cur 9, cell r.cur 57, cell r.cur 58]), (1 : F)) ∈ events := by
  have sent := h.requestAt (bus := 147) (message := [c 9, c 57, c 58]) (by decide)
  simpa only [List.map_cons, List.map_nil, total] using sent

/-- The branch checks of `shape-const`, read from its polynomials: the
head record is a constant of the slot in column 9, the slot is not an
eliminator, a binary primitive is not applied to two arguments and the
successor primitive is not applied to one. The class is column 57 and the
number of arguments is column 6. -/
structure ConstChecks (r : Frame) : Prop where
  kind : cell r.cur 43 = 3
  slot : cell r.cur 44 = cell r.cur 9
  elim : cell r.cur 58 = 0
  binary : cell r.cur 57 ≠ 0 → cell r.cur 57 ≠ 15 → cell r.cur Member.length ≠ 2
  unary : cell r.cur 57 = 15 → cell r.cur Member.length ≠ 1

theorem Selected.constChecks (h : Selected .const params r events x) : ConstChecks r := by
  have kind := h.gated (poly := c 43 -ₑ k 3) (by decide)
  have slot := h.gated (poly := c 44 -ₑ c 9) (by decide)
  have elim := h.gated (poly := c 58) (by decide)
  have none := h.indicator (value := c 57) (bit := 59) (inverse := 60)
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have succ := h.indicator (value := k (-15) +ₑ c 57) (bit := 61) (inverse := 62)
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have two := h.indicator (value := k (-2) +ₑ c Member.length) (bit := 63) (inverse := 64)
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have one := h.indicator (value := k (-1) +ₑ c Member.length) (bit := 65) (inverse := 66)
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have binary := h.gated
    (poly := (k 1 +ₑ c 59 *ₑ k (-1) +ₑ c 61 *ₑ k (-1)) *ₑ c 63 -ₑ c 67) (by decide)
  have unary := h.gated (poly := c 61 *ₑ c 65 -ₑ c 68) (by decide)
  have absent := h.gated (poly := c 67 +ₑ c 68) (by decide)
  simp only [total] at kind slot elim none succ two one binary unary absent
  refine ⟨by grind, by grind, elim, ?_, ?_⟩
  · intro notNone notSucc isTwo
    have noneOff : cell r.cur 59 = 0 := by
      rcases none with ⟨zero, _⟩ | ⟨_, off⟩
      · exact absurd zero notNone
      · exact off
    have succOff : cell r.cur 61 = 0 := by
      rcases succ with ⟨zero, _⟩ | ⟨_, off⟩
      · exact absurd (by grind) notSucc
      · exact off
    have twoOn : cell r.cur 63 = 1 := by
      rcases two with ⟨_, on⟩ | ⟨nonzero, _⟩
      · exact on
      · exact absurd (by rw [isTwo]; decide) nonzero
    rw [noneOff, succOff, twoOn] at binary
    rw [succOff] at unary
    have contra : (1 : F) = 0 := by grind
    exact absurd contra (by decide)
  · intro isSucc isOne
    have succOn : cell r.cur 61 = 1 := by
      rcases succ with ⟨_, on⟩ | ⟨nonzero, _⟩
      · exact on
      · exact absurd (by rw [isSucc]; decide) nonzero
    have oneOn : cell r.cur 65 = 1 := by
      rcases one with ⟨_, on⟩ | ⟨nonzero, _⟩
      · exact on
      · exact absurd (by rw [isOne]; decide) nonzero
    have twoOff : cell r.cur 63 = 0 := by
      rcases two with ⟨zero, _⟩ | ⟨_, off⟩
      · rw [isOne] at zero
        exact absurd zero (by decide)
      · exact off
    rw [twoOff] at binary
    rw [succOn, oneOn] at unary
    have contra : (1 : F) = 0 := by grind
    exact absurd contra (by decide)

end Const

section Other

variable {params : Array F} {r : Frame} {events : List Event} {x : F}

/-- The branch check of `shape-other`, read from its polynomials: the tag
of the head record, column 19, is a free variable, sort, pi, natural
literal or string literal, or it is a lambda and the number of arguments,
column 6, is zero. -/
def OtherCheck (r : Frame) : Prop :=
  cell r.cur 19 = 1 ∨ cell r.cur 19 = 2 ∨ cell r.cur 19 = 6 ∨ cell r.cur 19 = 9 ∨
    cell r.cur 19 = 10 ∨ (cell r.cur 19 = 5 ∧ cell r.cur Member.length = 0)

theorem Selected.otherCheck (h : Selected .other params r events x) : OtherCheck r := by
  have tag (value : F) (bit inverse : Nat)
      (mem : ∀ e ∈ isZero 1 (k value +ₑ c 19) bit inverse, e ∈ Member.other.zeros) :
      cell r.cur 19 = -value ∨ cell r.cur bit = 0 := by
    rcases h.indicator (value := k value +ₑ c 19) mem with ⟨zero, _⟩ | ⟨_, off⟩
    · simp only [total] at zero
      exact .inl (by grind)
    · exact .inr off
  have fvar := tag (-1) 27 28
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have sort := tag (-2) 29 30
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have pi := tag (-6) 31 32
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have nat := tag (-9) 33 34
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have str := tag (-10) 35 36
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have lam := tag (-5) 37 38
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have bare := h.indicator (value := c Member.length) (bit := 39) (inverse := 40)
    (by intro e he; simp only [isZero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)
  have product := h.gated (poly := c 37 *ₑ c 39 -ₑ c 41) (by decide)
  have exactlyOne := h.gated
    (poly := c 27 +ₑ c 29 +ₑ c 31 +ₑ c 33 +ₑ c 35 +ₑ c 41 -ₑ k 1) (by decide)
  simp only [total] at bare product exactlyOne
  rcases fvar with eq | fvarOff
  · exact .inl eq
  rcases sort with eq | sortOff
  · exact .inr (.inl eq)
  rcases pi with eq | piOff
  · exact .inr (.inr (.inl eq))
  rcases nat with eq | natOff
  · exact .inr (.inr (.inr (.inl eq)))
  rcases str with eq | strOff
  · exact .inr (.inr (.inr (.inr (.inl eq))))
  rw [fvarOff, sortOff, piOff, natOff, strOff] at exactlyOne
  refine .inr (.inr (.inr (.inr (.inr ?_))))
  rcases lam with eq | lamOff
  · refine ⟨eq, ?_⟩
    rcases bare with ⟨zero, _⟩ | ⟨_, bareOff⟩
    · exact zero
    · rw [bareOff] at product
      have contra : (1 : F) = 0 := by grind
      exact absurd contra (by decide)
  · rw [lamOff] at product
    have contra : (1 : F) = 0 := by grind
    exact absurd contra (by decide)

end Other

end VLean.K.Shape
