import Proof.K.Family.Seal.Inventory
import Proof.K.Nested.Header.Anchor

/-! The selected rows of a staged block, the provider rows of its buses, and
one seal for each rank.

A private seal provides `PrivateFamilyUse` once and no register requests it.
So every seal is public and provides the admission of its rank once. The
interface roots request each rank at most once. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member)
open Judgment.Normal (Active checkBus)
open Nested.Header (Site RowAt Emits Single emits_of_mem provided_of_requested provider_unique single_of_check)

open private admission_request_unique from Proof.K.Nested.Header.Anchor

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Row `j` of the AIR of the rule `m`, selected for this rule. -/
structure Row (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (m : Member) (j : Nat) (r : Frame) : Prop where
  place : ∃ a, RowAt key pvs traces m.air j a r
  active : Active params events m r

theorem Row.frame_eq {m m' : Member} {j : Nat} {r r' : Frame} (h : Row key params pvs traces events m j r)
    (h' : Row key params pvs traces events m' j r') (air : m.air = m'.air) : r = r' := by
  obtain ⟨_, h⟩ := h.place
  obtain ⟨_, h'⟩ := h'.place
  exact (h.unique (air ▸ h')).2

/-! ## The parts of the inventory -/

private theorem bus_check (checked : checkInventory key = true) {bus : Nat} {members : List Member}
    (listed : (bus, members) ∈ buses) : checkBus key bus members = true := by
  simp only [checkInventory, Bool.and_eq_true, List.all_eq_true] at checked
  exact checked.1.1.1.1.1 _ listed

private theorem content_check (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) :
    (key.circuit.airs[m.air]?).any (contains m) = true := by
  simp only [checkInventory, Bool.and_eq_true, List.all_eq_true] at checked
  exact checked.1.1.1.1.2 _ listed

private theorem chain_check (checked : checkInventory key = true) : checkChain key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.1.2

private theorem private_check (checked : checkInventory key = true) : checkPrivate key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.2

private theorem admission_check (checked : checkInventory key = true) : checkAdmission key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.2

theorem header_check (checked : checkInventory key = true) : Nested.Header.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.2

theorem spans_check (checked : checkInventory key = true) : Spans.checkInventory key = true := by
  have checked := header_check checked
  simp only [Nested.Header.checkInventory, Bool.and_eq_true] at checked
  exact checked.2

/-! ## Selected rows -/

/-- A selected row carries the listed polynomials, requests and bounds. -/
theorem row_of_selected (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {a : Air} {r : Frame}
    (at_ : RowAt key pvs traces m.air j a r) (live : cell r.cur m.selector = 1) :
    Row key params pvs traces events m j r := by
  have content := content_check checked listed
  simp only [at_.1, Option.any_some, contains, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨⟨a, at_⟩, live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

/-- The selectors of the three rows are bits. -/
theorem selector_bit (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {a : Air} {r : Frame}
    (at_ : RowAt key pvs traces m.air j a r) : cell r.cur m.selector = 0 ∨ cell r.cur m.selector = 1 := by
  have content := content_check checked listed
  simp only [at_.1, Option.any_some, contains, Bool.and_eq_true] at content
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  exact Range.requestCountBit_sound content.1.1.1 (row_total accepted).1

/-- The listed row with the contents of a provider. -/
private theorem provider_row : ∀ x ∈ buses, ∀ m ∈ x.2, ∃ m' ∈ rows, m'.air = m.air ∧
    m'.selector = m.selector ∧ m'.zeros = m.zeros ∧ m'.reads = m.reads ∧ m'.splits = m.splits := by
  simp [buses, rows, done, summary, start]

/-- A unit read of a listed bus has a selected row as its provider. -/
theorem row_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {members : List Member} {msg : List F}
    (listed : (bus, members) ∈ buses) (internal : bus ≠ 2) (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ j r, Row key params pvs traces events m j r ∧ m.message.map (total params r) = msg := by
  have routes := bus_check checked listed
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation matched
  obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := site.origin batch
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params r it.count = count := congrArg Prod.snd eq
  obtain ⟨out, accepted, _⟩ := place.checked batch.evaluation
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).1 a mem) it (List.fst_mem_of_mem_zipIdx itAt)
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
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 m among
    have layout : m.matches a = true := by simpa only [place.1, Option.any_some] using check
    have nonzero : cell r.cur m.mult ≠ 0 := by
      intro z
      have : -cell r.cur m.mult = count := countEq
      rw [z] at this
      exact notZero this.symm
    have live := m.selected ((row_total accepted).1 m.off (m.off_mem layout)) nonzero
    obtain ⟨m', mem', airEq, sel, zeros, reads, splits⟩ := provider_row _ listed m among
    have row := row_of_selected batch checked mem' (airEq ▸ place) (sel ▸ live)
    refine ⟨m, among, s.row, r, ⟨⟨a, place⟩, live, ?_, ?_, ?_⟩, congrArg (fun e : Event => e.1.2) eq⟩
    · exact fun h => row.active.zero (zeros ▸ h)
    · exact fun h => row.active.send (reads ▸ h)
    · exact fun h => row.active.bound (splits ▸ h)

/-- A provider with the contents of a listed row gives that row. -/
theorem Row.as {m m' : Member} {j : Nat} {r : Frame} (h : Row key params pvs traces events m j r)
    (air : m'.air = m.air) (sel : m'.selector = m.selector) (zeros : m'.zeros = m.zeros)
    (reads : m'.reads = m.reads) (splits : m'.splits = m.splits) :
    Row key params pvs traces events m' j r :=
  ⟨air ▸ h.place, sel ▸ h.active.live, fun mem => h.active.zero (zeros ▸ mem),
    fun mem => h.active.send (reads ▸ mem), fun mem => h.active.bound (splits ▸ mem)⟩

/-! ## The registers of the member chain -/

theorem chain_single (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) : Single events 73 := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true] at list
  exact single_of_check batch list.1.1

/-- The rule of a register. -/
def Port.rule (x : Port) : Member := if x.air = 213 then group else member

private theorem port_rule : ∀ x ∈ ports, x.rule ∈ rows ∧ x.rule.air = x.air ∧ x.rule.selector = x.selector := by
  simp [ports, startPort, endPort, takePort, nextPort, Port.rule, rows, group, member]

/-- A counted event on bus 73 comes from one of the four registers on a
selected row. -/
theorem port_of_event (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {s : Site} {msg : List F} {n : F}
    (h : Emits key params pvs traces s ((73, msg), n)) (nonzero : n ≠ 0) :
    ∃ x ∈ ports, ∃ r, s = ⟨x.air, s.row, x.register⟩ ∧ Row key params pvs traces events x.rule s.row r ∧
      emit params r x.interaction = ((73, msg), n) := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true] at list
  obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := h.origin batch
  have bus : it.bus = 73 := congrArg (fun e : Event => e.1.1) eq
  have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.2 a mem) _ itAt
  simp only [bus, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at route
  obtain ⟨x, among, ⟨air, register⟩, rfl⟩ := route
  obtain ⟨air', j, m⟩ := s
  simp only at id place register
  have : air' = x.air := id.symm.trans air
  subst this register
  obtain ⟨listed, airEq, sel⟩ := port_rule x among
  have live : cell r.cur x.rule.selector = 1 := by
    refine (selector_bit batch checked listed (airEq ▸ place)).resolve_left fun z => nonzero ?_
    have count : total params r x.interaction.count = n := congrArg Prod.snd eq
    rw [← count]
    rw [sel] at z
    simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;>
      simp only [startPort, endPort, takePort, nextPort] at z ⊢ <;> simp only [total, z] <;> decide
  exact ⟨x, among, r, rfl, row_of_selected batch checked listed (airEq ▸ place) live, eq⟩

/-- A selected row emits at each of its registers. -/
theorem Row.emits {x : Port} {j : Nat} {r : Frame} (h : Row key params pvs traces events x.rule j r)
    (checked : checkInventory key = true) (among : x ∈ ports) :
    Emits key params pvs traces ⟨x.air, j, x.register⟩ (emit params r x.interaction) := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true] at list
  obtain ⟨a, at_⟩ := h.place
  rw [(port_rule x among).2.1] at at_
  have register := list.2 x among
  rw [at_.1, Option.any_some, decide_eq_true_eq] at register
  exact ⟨a, r, _, at_, register, rfl⟩

/-! ## Seals -/

theorem emits_register {i n j : Nat} {a : Air} {r : Frame} {it : Interaction}
    (at_ : RowAt key pvs traces i j a r)
    (check : (key.circuit.airs[i]?).any (fun a => decide (a.interactions[n]? = some it)) = true) :
    Emits key params pvs traces ⟨i, j, n⟩ (emit params r it) := by
  rw [at_.1, Option.any_some, decide_eq_true_eq] at check
  exact ⟨a, r, it, at_, check, rfl⟩

/-- No seal is private. The provision of a private seal on bus 153 has no request. -/
theorem seal_public (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events group j r) : cell r.cur 117 = 0 := by
  have list := private_check checked
  simp only [checkPrivate, Bool.and_eq_true] at list
  have same := h.active.column (col := 117) (rhs := c 119) (by decide)
  obtain ⟨a, at_⟩ := h.place
  have give := emits_register (params := params) at_ list.2
  have single := single_of_check batch list.1.1
  have live : cell r.cur 4 = 1 := h.active.live
  have bit := single _ (give.mem batch.evaluation) rfl
  simp only [emit, privateGive, total, live] at give bit
  simp only [total] at same
  rw [same]
  have never : ∀ {msg : List F} {s : Site}, ¬ Emits key params pvs traces s ((153, msg), 1) := by
    intro msg s h
    obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := h.origin batch
    have bus : it.bus = 153 := congrArg (fun e : Event => e.1.1) eq
    have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.2 a mem) _
      (List.fst_mem_of_mem_zipIdx itAt)
    simp only [bus, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at route
    obtain ⟨air, rfl⟩ := route
    have count : -(cell r.cur 4 * cell r.cur 119) = 1 := congrArg Prod.snd eq
    rw [id.symm.trans air] at place
    rcases selector_bit batch checked (m := group) (by simp [rows]) place with off | on
    · rw [show cell r.cur 4 = 0 from off] at count
      exact absurd (count.symm.trans (by grind)) (by decide : (1 : F) ≠ 0)
    · have bit := (row_of_selected batch checked (m := group) (by simp [rows]) place on).active.poly
        (e := c 119 *ₑ (k (-1) +ₑ c 119)) (by decide)
      rw [show cell r.cur 4 = 1 from on] at count
      simp only [total] at bit
      rcases (babyBear_mul_eq_zero _ _).mp bit with z | one
      · rw [z] at count
        exact absurd count (by decide)
      · rw [show cell r.cur 119 = 1 by grind] at count
        exact absurd count (by decide)
  rcases bit with zero | one | minus
  · grind
  · rw [one] at give
    exact (never give).elim
  · rw [minus] at give
    obtain ⟨_, take⟩ := Nested.Header.requested_of_provided batch single (by decide) give
    exact (never take).elim

/-- One seal for each rank. -/
theorem seal_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events group j r) (h' : Row key params pvs traces events group j' r')
    (rank : cell r.cur 90 = cell r'.cur 90) : j = j' ∧ r = r' := by
  have give : ∀ {j r}, Row key params pvs traces events group j r →
      Emits key params pvs traces ⟨213, j, 302⟩ ((131, [cell r.cur 90]), -1) := by
    intro j r h
    obtain ⟨a, at_⟩ := h.place
    have give := emits_register (params := params) (i := 213) at_ (admission_check checked)
    have live : cell r.cur 4 = 1 := h.active.live
    have open_ := h.active.poly (e := (k 1 +ₑ c 117 *ₑ k (-1)) -ₑ c 118) (by decide)
    simp only [total, seal_public batch checked h] at open_
    have one : cell r.cur 118 = 1 := by grind
    simpa only [emit, admissionGive, total, live, one, List.map_cons, List.map_nil, Fin.mul_one] using give
  have single : Single events 131 := by
    have list := header_check checked
    simp only [Nested.Header.checkInventory, Nested.Header.checkAdmission, Bool.and_eq_true] at list
    exact single_of_check batch list.1.2.1.1.1
  have site := provider_unique batch single (by decide)
    (fun _ _ => admission_request_unique batch (header_check checked)) (give h) (rank ▸ give h')
  have same : j = j' := congrArg Site.row site
  subst same
  exact ⟨rfl, h.frame_eq h' rfl⟩

end VLean.K.Family.Seal
