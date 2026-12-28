import Proof.K.Slot.FamilyIds.Inventory
import Proof.K.Family.Seal
import Proof.K.Nested.Publication.Rows

/-! The rows behind the events on the buses of `Inventory`. A unit request is
answered by a selected row with a listed provider, and a message that is
provided once is requested by a selected row. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member)
open Judgment.Normal (Active)
open Nested.Header (RowAt Emits Single emits_of_mem requested_of_provided contains)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {a : Air} {out : List Event} {bus : Nat} {ports : List Port} {msg : List F}

theorem gated_sound {gate : Nat} {count : Swirl.Expr} (checked : gated a.zeros gate count = true)
    (bit : cell r.cur gate = 0 ∨ cell r.cur gate = 1)
    (zeros : ∀ e ∈ a.zeros, total params r e = 0) (nonzero : total params r count ≠ 0) :
    cell r.cur gate = 1 := by
  refine bit.resolve_left fun off => nonzero ?_
  unfold gated at checked
  split at checked
  · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
    rcases checked with (rfl | mem) | mem
    · exact off
    · have z := zeros _ mem
      simp only [total, off] at z ⊢
      grind
    · have z := zeros _ mem
      simp only [total, off] at z ⊢
      grind
  · rw [beq_iff_eq] at checked
    subst checked
    simp only [total, off, Fin.zero_mul]
  · contradiction

theorem row_of_contains (batch : Batch key params pvs heights traces events) {m : Member} {j : Nat}
    (at_ : RowAt key pvs traces m.air j a r) (content : contains m a = true)
    (live : cell r.cur m.selector = 1) : Row key params pvs traces events m j r := by
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨⟨a, at_⟩, Nested.Publication.active_of_row batch content accepted included live⟩

theorem selector_bit {m : Member} (content : contains m a = true)
    (zeros : ∀ e ∈ a.zeros, total params r e = 0) :
    cell r.cur m.selector = 0 ∨ cell r.cur m.selector = 1 := by
  simp only [contains, Bool.and_eq_true] at content
  exact Range.requestCountBit_sound content.1.1.1 zeros

/-- A selected row with the message of a port. -/
structure Uses (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (p : Port) (msg : List F) (r : Frame) :
    Prop where
  row : ∃ j, Row key params pvs traces events p.rule j r
  message : p.message.map (total params r) = msg
  count : total params r p.count ≠ 0

theorem port_of_event (batch : Batch key params pvs heights traces events)
    (checked : checkPorts key bus ports = true) {n : F} (mem : ((bus, msg), n) ∈ events)
    (nonzero : n ≠ 0) :
    ∃ p ∈ ports, ∃ r, Uses key params pvs traces events p msg r ∧
      (p.flow = .take → n = 1) ∧ (p.flow = .once → n = -1) := by
  simp only [checkPorts, Bool.and_eq_true] at checked
  obtain ⟨s, emits⟩ := emits_of_mem batch.evaluation mem
  obtain ⟨a, r, it, at_, id, member, itAt, eq⟩ := emits.origin batch
  have route := List.all_eq_true.mp (List.all_eq_true.mp checked.1 a member) it
    (List.fst_mem_of_mem_zipIdx itAt)
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  simp only [busEq, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at route
  obtain ⟨p, listed, air, rfl⟩ := route
  have content := List.all_eq_true.mp checked.2 p listed
  have place : s.air = p.rule.air := id.symm.trans air
  rw [place] at at_
  rw [at_.1, Option.any_some] at content
  simp only [Port.check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at content
  obtain ⟨⟨gate, bit⟩, content⟩ := content
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  have zeros := (row_total accepted).1
  have message : p.message.map (total params r) = msg := by
    have := congrArg (fun e : Event => e.1.2) eq
    cases flow : p.flow <;> simpa only [emit, Port.interaction, flow] using this
  have count : total params r (p.interaction bus).count = n := congrArg Prod.snd eq
  have value : total params r p.count ≠ 0 := by
    intro z
    apply nonzero
    rw [← count]
    cases flow : p.flow <;> simp only [Port.interaction, flow, total, z] <;> rfl
  refine ⟨p, listed, r, ⟨⟨s.row, row_of_contains batch at_ content
    (gated_sound gate (selector_bit content zeros) zeros value)⟩, message, value⟩, ?_, ?_⟩
  · intro flow
    have one := (Range.requestCountBit_sound (bit.resolve_left (by rw [flow]; decide)) zeros).resolve_left value
    simpa only [Port.interaction, flow, one] using count.symm
  · intro flow
    have one := (Range.requestCountBit_sound (bit.resolve_left (by rw [flow]; decide)) zeros).resolve_left value
    simpa only [Port.interaction, flow, total, one] using count.symm

/-- The provider of a unit request. -/
theorem provider_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkPorts key bus ports = true) (internal : bus ≠ 2)
    (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ p ∈ ports, p.flow ≠ .take ∧ ∃ r, Uses key params pvs traces events p msg r := by
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨n, mem, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨p, listed, r, uses, take, _⟩ := port_of_event batch checked mem notZero
  exact ⟨p, listed, fun flow => notOne (take flow), r, uses⟩

/-- The request of a message that is provided once. -/
theorem consumer_of_provided (batch : Batch key params pvs heights traces events)
    (checked : checkPorts key bus ports = true) (internal : bus ≠ 2)
    (single : ports.all (fun p => p.flow != .serve) = true)
    (sent : ((bus, msg), (-1 : F)) ∈ events) :
    ∃ p ∈ ports, p.flow = .take ∧ ∃ r, Uses key params pvs traces events p msg r := by
  have counts : Single events bus := by
    intro e mem on
    by_cases zero : e.2 = 0
    · exact .inl zero
    obtain ⟨⟨b, msg⟩, n⟩ := e
    cases on
    obtain ⟨p, listed, _, _, take, once⟩ := port_of_event batch checked mem zero
    have flow := List.all_eq_true.mp single p listed
    cases h : p.flow
    · exact .inr (.inl (take h))
    · exact .inr (.inr (once h))
    · rw [h] at flow
      contradiction
  obtain ⟨s, emits⟩ := emits_of_mem batch.evaluation sent
  obtain ⟨s', request⟩ := requested_of_provided batch counts internal emits
  obtain ⟨p, listed, r, uses, _, once⟩ :=
    port_of_event batch checked (request.mem batch.evaluation) (by decide)
  refine ⟨p, listed, ?_, r, uses⟩
  cases h : p.flow
  · rfl
  · exact absurd (once h) (by decide)
  · have flow := List.all_eq_true.mp single p listed
    rw [h] at flow
    contradiction

theorem bus_checked (checked : checkInventory key = true) (listed : (bus, ports) ∈ buses) :
    checkPorts key bus ports = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact List.all_eq_true.mp checked.1 _ listed

/-- One compression of the tables before AIR 211. -/
theorem absorbed {m : Member} (h : Active params events m r) {left right next : Nat}
    (compress : UnitCompressLogged log events) (mem : absorb m.selector left right next ∈ m.reads) :
    (⟨rowDigest r left, rowDigest r right, rowDigest r next⟩ : Call) ∈ log := by
  let raw := (List.range 8).map fun i => cell r.cur (next + i) + cell r.cur (left + i) * (-1)
  have event : ((2, rowDigest r left ++ rowDigest r right ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, absorb, LevelNorm.need, List.map_append, Nested.Publication.digest_total,
      List.map_map, Function.comp_def, total, raw, h.live] using h.send mem
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [rowDigest]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (rowDigest r left) = rowDigest r next := by
    apply List.ext_getElem (by simp [raw, rowDigest])
    intro i _ _
    simp only [List.getElem_zipWith, raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  rwa [feed] at call

end VLean.K.Slot.FamilyIds
