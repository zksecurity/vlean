import Proof.K.Judgment.Normal.Inventory
import Proof.K.Judgment.Application.Stores

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Expressions
open LevelNorm (Member Split on eq need natural)
open Application (ExprRequest)
local notation "c" => Swirl.Expr.cur

/-- The selected row of a rule that supplies a matching provider event. -/
structure Active (params : Array F) (events : List Event) (m : Member) (r : Frame) : Prop where
  live : cell r.cur m.selector = 1
  zero : ∀ {e}, e ∈ m.zeros → total params r e = 0
  send : ∀ {it}, it ∈ m.reads → emit params r it ∈ events
  bound : ∀ {s : Split}, s ∈ m.splits →
    total params r s.gate = 1 → (total params r s.value).val < 2 ^ 28

theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {rules : List Member} {message : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkBus key bus rules = true)
    (internal : bus ≠ 2) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ m ∈ rules, ∃ r, Active params events m r ∧ m.message.map (total params r) = message := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eventEq⟩ :=
    Stores.event_origin batch.evaluation matched
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eventEq
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a (List.mem_of_getElem? airAt)) it registered
  simp only [busEq, bne_self_eq_false, Bool.false_or] at classified
  split at classified
  · have bit := Range.requestCountBit_sound classified (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eventEq] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨m, listed, hm⟩ := List.any_eq_true.mp classified
    obtain ⟨idAt, itEq⟩ := Bool.and_eq_true_iff.mp hm
    have sameIt := beq_iff_eq.mp itEq
    subst it
    have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans (beq_iff_eq.mp idAt)
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m listed
    have matchedLayout : m.matches a = true := by simpa only [airAt, Option.any_some] using check
    have off := (row_total accepted).1 m.off (m.off_mem matchedLayout)
    have nonzero : cell (frameAt trace pv j).cur m.mult ≠ 0 := by
      intro z
      have countEq : -cell (frameAt trace pv j).cur m.mult = count := congrArg Prod.snd eventEq
      rw [z] at countEq
      exact notZero countEq.symm
    exact ⟨m, listed, frameAt trace pv j,
      ⟨m.selected off nonzero, fun mem => (row_total accepted).1 _ (m.zero_mem matchedLayout mem),
        fun mem => included _ (L.row_emit accepted (m.read_mem matchedLayout mem)),
        fun mem gate => (Range.split_of_row batch.bounds accepted included (m.split_mem matchedLayout mem) gate).2⟩,
      congrArg (fun e : Event => e.1.2) eventEq⟩

variable {params : Array F} {events : List Event} {m : Member} {r : Frame}

theorem Active.poly (h : Active params events m r) {e : Swirl.Expr}
    (mem : on m.selector e ∈ m.zeros) : total params r e = 0 := by
  simpa only [on, total, h.live, Fin.one_mul] using h.zero mem

theorem Active.column (h : Active params events m r) {col : Nat} {rhs : Swirl.Expr}
    (mem : eq m.selector col rhs ∈ m.zeros) : cell r.cur col = total params r rhs := by
  have z := h.poly (e := .sub (c col) rhs) mem
  simp only [total] at z
  grind

theorem Active.request (h : Active params events m r) {bus : Nat} {message : List Swirl.Expr}
    (mem : need m.selector bus message ∈ m.reads) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  simpa only [need, emit, total, h.live] using h.send mem

theorem Active.record (h : Active params events m r) {bus start width : Nat}
    (mem : Normal.record m.selector bus start width ∈ m.reads) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [L.cols, List.map_map, Function.comp_def, total] using h.request mem

theorem Active.expr (h : Active params events m r) {start : Nat}
    (mem : Normal.record m.selector 3 start 9 ∈ m.reads) : ExprRequest events r start :=
  h.record mem

theorem Active.natBound (h : Active params events m r) {col : Nat}
    (mem : natural m.selector col ∈ m.splits) : (cell r.cur col).val < 2 ^ 28 :=
  h.bound mem h.live

theorem Active.child_lt (h : Active params events m r) {parent child lo hi : Nat}
    (own : natural m.selector parent ∈ m.splits)
    (diff : ⟨c m.selector, childDifference parent child, lo, hi⟩ ∈ m.splits)
    (childBound : (cell r.cur child).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur parent).val :=
  (Range.lt28 childBound (h.natBound own) (h.bound diff h.live)
    (Range.strictDifferenceMatches_sound (diff := childDifference parent child)
      (left := c child) (right := c parent) (by simp [Range.strictDifferenceMatches, childDifference, previous]))).1

theorem Active.test (h : Active params events m r) {value : Swirl.Expr} {bit inverse : Nat}
    (mem : ∀ e ∈ tagTests m.selector value bit inverse, e ∈ m.zeros) :
    cell r.cur bit = (if total params r value = 0 then 1 else 0) := by
  have prod := h.poly (e := .mul value (c bit)) (mem _ (by simp [tagTests]))
  have inv := h.poly (e := .sub (.mul value (c inverse)) (.add (.lit 1) (.mul (c bit) (.lit (-1)))))
    (mem _ (by simp [tagTests]))
  simp only [total] at prod inv
  split
  · next same => rw [same] at inv; grind
  · next ne => exact ((babyBear_mul_eq_zero _ _).mp prod).resolve_left ne

theorem Active.tag (h : Active params events m r) {col bit inverse : Nat} {tag : F}
    (mem : ∀ e ∈ tagTests m.selector (.add (.lit (-tag)) (c col)) bit inverse, e ∈ m.zeros) :
    (cell r.cur col = tag → cell r.cur bit = 1) ∧ (cell r.cur col ≠ tag → cell r.cur bit = 0) := by
  have test := h.test mem
  constructor
  · intro same
    have z : total params r (.add (.lit (-tag)) (c col)) = 0 := by
      simp only [total, same]
      grind
    simpa only [ite_eq_left z] using test
  · intro different
    have nz : total params r (.add (.lit (-tag)) (c col)) ≠ 0 := by
      simp only [total]
      grind
    simpa only [ite_eq_right nz] using test

end VLean.K.Judgment.Normal
