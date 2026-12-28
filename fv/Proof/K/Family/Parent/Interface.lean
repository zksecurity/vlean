import Proof.K.Family.Seal.Rows
import Proof.K.Nested.Publication.Address

/-! One interface root for each admission rank.

A public member binds the root of its block to the interface root of its
admission rank, which it requests on bus 139. AIR 70 alone provides this bus.
The rows of AIR 70 also request the admission of their rank, and each rank has
at most one such request. So two requests on bus 139 with the same rank have
the same digest. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions
open LevelNorm (Member need)
open Judgment.Normal (checkBus)
open Nested.Publication (digest digest_total)
open ExportCore (rowDigest)
open Seal (Row)

open private admission_request_unique from Proof.K.Nested.Header.Anchor

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The provider of a unit request, with its position in the traces. -/
theorem row_of_request (batch : Batch key params pvs heights traces events) {bus : Nat}
    {members : List Member} {msg : List F} (checked : checkBus key bus members = true)
    (internal : bus ≠ 2) (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ j r, Row key params pvs traces events m j r ∧ m.message.map (total params r) = msg := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨s, site⟩ := Nested.Header.emits_of_mem batch.evaluation matched
  obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := site.origin batch
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params r it.count = count := congrArg Prod.snd eq
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a mem) it (List.fst_mem_of_mem_zipIdx itAt)
  simp only [busEq, bne_self_eq_false, Bool.false_or] at classified
  split at classified
  · have bit := Range.requestCountBit_sound classified (row_total accepted).1
    rw [countEq] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨m, among, hm⟩ := List.any_eq_true.mp classified
    obtain ⟨idAt, itEq⟩ := Bool.and_eq_true_iff.mp hm
    have sameIt := beq_iff_eq.mp itEq
    subst it
    have air : s.air = m.air := id.symm.trans (beq_iff_eq.mp idAt)
    rw [air] at place
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m among
    have layout : m.matches a = true := by simpa only [place.1, Option.any_some] using check
    have nonzero : cell r.cur m.mult ≠ 0 := by
      intro z
      have : -cell r.cur m.mult = count := countEq
      rw [z] at this
      exact notZero this.symm
    have live := m.selected ((row_total accepted).1 m.off (m.off_mem layout)) nonzero
    simp only [LevelNorm.Member.matches, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at layout
    obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := layout
    exact ⟨m, among, s.row, r, ⟨⟨a, place⟩, live, fun mem => (row_total accepted).1 _ (zeros _ mem),
      fun mem => included _ (L.row_emit accepted (reads _ mem)),
      fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩,
      congrArg (fun e : Event => e.1.2) eq⟩

/-- The row of AIR 70 that provides the interface root of the rank in column 1. -/
def interfaceRoot : Member where
  selector := 0
  bus := 139
  message := c 1 :: digest 18
  zeros := []
  reads := [need 0 131 [c 1]]
  splits := []
  air := 70
  mult := 29
  grouped := false

def checkInterface (key : OracleCircuit) : Bool := checkBus key 139 [interfaceRoot]

/-- Requests with the same rank have the same interface root. -/
theorem interface_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInterface key = true) (header : Nested.Header.checkInventory key = true)
    {q : F} {d d' : Digest} (left : ((139, q :: d), (1 : F)) ∈ events)
    (right : ((139, q :: d'), (1 : F)) ∈ events) : d = d' := by
  have provided : ∀ {d : Digest}, ((139, q :: d), (1 : F)) ∈ events →
      ∃ j r n, Row key params pvs traces events interfaceRoot j r ∧ rowDigest r 18 = d ∧
        Nested.Header.Emits key params pvs traces ⟨70, j, n⟩ ((131, [q]), 1) := by
    intro d sent
    obtain ⟨m, among, j, r, row, msg⟩ := row_of_request batch checked (by decide) sent
    obtain rfl := List.mem_singleton.mp among
    simp only [interfaceRoot, List.map_cons, digest_total, total, List.cons.injEq] at msg
    obtain ⟨rfl, value⟩ := msg
    obtain ⟨a, at_⟩ := row.place
    have shape := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 interfaceRoot
      (List.mem_singleton.mpr rfl)
    simp only [at_.1, Option.any_some, LevelNorm.Member.matches, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at shape
    obtain ⟨n, reg⟩ := List.getElem?_of_mem (shape.1.2 (need 0 131 [c 1]) (by simp [interfaceRoot]))
    have live : cell r.cur 0 = 1 := row.active.live
    exact ⟨j, r, n, row, value, a, r, _, at_, reg, by
      simp only [emit, need, List.map_cons, List.map_nil, total, live]⟩
  obtain ⟨j, r, n, row, rfl, ask⟩ := provided left
  obtain ⟨j', r', n', row', rfl, ask'⟩ := provided right
  have same : j = j' := congrArg Nested.Header.Site.row (admission_request_unique batch header ask ask')
  subst same
  rw [row.frame_eq row' rfl]

end VLean.K.Family.Parent
