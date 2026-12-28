import Proof.K.Judgment.Binders.Stores
import Proof.K.Arrays.Get

/-! The bus 11 providers, including the projection and let cases in grouped
AIRs, and the bus 33 provider for the scope of the expression array. -/

set_option autoImplicit false
namespace VLean.K.Abstraction
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

structure Layout where
  rule : Structural.Rule
  gate : Nat
  sends : List Interaction

def request (bus gate : Nat) (msg : List Swirl.Expr) : Interaction :=
  ⟨bus, msg, c gate, 1⟩

def record (bus gate start width : Nat) : Interaction :=
  request bus gate ((List.range' start width).map c)

def Layout.off (l : Layout) : Swirl.Expr :=
  if l.gate = 0 then Stores.off l.rule.mult else (k 1 -ₑ c l.gate) *ₑ c l.rule.mult

def Layout.matches (bus : Nat) (l : Layout) (a : Air) : Bool :=
  a.id == l.rule.air && a.interactions.contains (l.rule.provider bus) &&
    a.zeros.contains l.off && Range.requestCountBit a.zeros (c l.gate) &&
    l.rule.reqs.all (Requirement.matches a) && l.sends.all a.interactions.contains

def checkBus (key : OracleCircuit) (bus : Nat) (layouts : List Layout) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i => i.bus != bus ||
    (if i.weight == 1 then Range.requestCountBit a.zeros i.count
     else layouts.any fun l => a.id == l.rule.air && i == l.rule.provider bus)) &&
  layouts.all fun l => (key.circuit.airs[l.rule.air]?).any (l.matches bus)

structure Active (l : Layout) (params : Array F) (events : List Event) (r : Frame) : Prop where
  live : cell r.cur l.gate = 1
  zero : ∀ poly, .zero poly ∈ l.rule.reqs → total params r poly = 0
  split : ∀ {gate value lo hi}, .split gate value lo hi ∈ l.rule.reqs →
    total params r gate = 1 → (total params r value).val < 2 ^ 28
  send : ∀ it ∈ l.sends, emit params r it ∈ events

theorem receive {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {layouts : List Layout} {message : List F}
    (batch : Batch key params pvs heights traces events) (localBus : bus ≠ 2)
    (inv : checkBus key bus layouts = true) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ l ∈ layouts, ∃ r, Active l params events r ∧ message = l.rule.cols.map (cell r.cur) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus localBus sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨all, complete⟩ := Bool.and_eq_true_iff.mp inv
  have guardIt := List.all_eq_true.mp (List.all_eq_true.mp all a (List.mem_of_getElem? airAt))
    it registered
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  simp only [actual, bne_self_eq_false, Bool.false_or] at guardIt
  split at guardIt
  · have count := Range.requestCountBit_sound guardIt (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  obtain ⟨l, mem, isRule⟩ := List.any_eq_true.mp guardIt
  simp only [Bool.and_eq_true, beq_iff_eq] at isRule
  obtain ⟨idAt, rfl⟩ := isRule
  have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
  subst index
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have same := Option.some.inj (accepted'.symm.trans accepted)
  subst out'
  have checked := List.all_eq_true.mp complete l mem
  simp only [airAt, Option.any_some, Layout.matches, Bool.and_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨⟨_, _⟩, off⟩, bit⟩, reqs⟩, sends⟩ := checked
  let r := frameAt trace pv j
  have inactive := (row_total accepted).1 _ off
  have count : -cell r.cur l.rule.mult = m := congrArg Prod.snd eq
  have nz : cell r.cur l.rule.mult ≠ 0 := by
    intro z
    rw [z] at count
    exact notZero (by simpa using count.symm)
  have live : cell r.cur l.gate = 1 := by
    rcases Range.requestCountBit_sound bit (row_total accepted).1 with zero | one
    · change cell r.cur l.gate = 0 at zero
      exfalso
      apply nz
      by_cases gate : l.gate = 0
      · have dead : cell r.cur 0 = 0 := gate ▸ zero
        simp only [Layout.off, gate, ite_true] at inactive
        exact (by have enabled := Stores.live_of_off inactive nz; rw [dead] at enabled; contradiction)
      · simp only [Layout.off, gate, ite_false] at inactive
        change (1 - cell r.cur l.gate) * cell r.cur l.rule.mult = 0 at inactive
        simpa [zero] using inactive
    · exact one
  refine ⟨l, mem, r, ⟨live, ?_, ?_, ?_⟩, ?_⟩
  · intro poly h
    exact L.row_zero accepted (of_decide_eq_true (List.all_eq_true.mp reqs _ h))
  · intro gate value lo hi h on
    exact (Range.split_of_row batch.bounds accepted included (List.all_eq_true.mp reqs _ h) on).2
  · intro it h
    exact included _ (L.row_emit accepted (List.contains_iff_mem.mp (List.all_eq_true.mp sends _ h)))
  · simpa only [emit, Structural.Rule.provider, List.map_map, Function.comp_def, total] using
      (congrArg (fun e : Event => e.1.2) eq).symm

theorem Active.column {l : Layout} {params : Array F} {events : List Event} {r : Frame}
    (h : Active l params events r) {gate col : Nat} {rhs : Swirl.Expr}
    (mem : equalWhen gate col rhs ∈ l.rule.reqs) (on : cell r.cur gate = 1) :
    cell r.cur col = total params r rhs := by
  have eq := h.zero _ mem
  by_cases z : rhs = k 0
  · subst rhs
    simpa [equalWhen, total, on, Fin.one_mul] using eq
  · simp only [z, ite_false, total, on, Fin.one_mul] at eq
    grind

theorem Active.requestAt {l : Layout} {params : Array F} {events : List Event} {r : Frame}
    (h : Active l params events r) {bus gate : Nat} {msg : List Swirl.Expr}
    (mem : request bus gate msg ∈ l.sends) (on : cell r.cur gate = 1) :
    ((bus, msg.map (total params r)), (1 : F)) ∈ events := by
  simpa only [emit, request, total, on] using h.send _ mem

theorem Active.recordAt {l : Layout} {params : Array F} {events : List Event} {r : Frame}
    (h : Active l params events r) {bus gate start width : Nat}
    (mem : record bus gate start width ∈ l.sends) (on : cell r.cur gate = 1) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [emit, record, request, List.map_map, Function.comp_def, total, on, L.cols] using
    h.send _ mem

def scope : Layout where
  rule := ⟨15, 20, [1, 2],
    [.split (c 0) (c 2) 3 4, .zero (c 0 *ₑ c 5 -ₑ c 11),
     equalWhen 11 12 (k 1), equalWhen 11 13 (c 2)]⟩
  gate := 0
  sends := [request 5 0 (c 1 :: (List.range' 5 6).map c), request 3 11 (c 7 :: (List.range' 12 8).map c),
    request 33 11 [c 6, k 1 +ₑ c 2]]

def skip : Layout where
  rule := ⟨109, 25, [4, 16, 1, 13, 4],
    [.split (c 0) (c 13) 14 15, .split (c 0) (c 1 +ₑ c 10 *ₑ k (-1)) 23 24]⟩
  gate := 0
  sends := [record 3 0 4 9, request 33 0 [c 16, c 1]]

def hit : Layout where
  rule := ⟨110, 47, [13, 40, 10, 37, 22],
    [.split (c 0) (c 34) 35 36, .split (c 0) (c 37) 38 39,
      equalWhen 0 14 (k 1), equalWhen 0 23 (k 0), equalWhen 0 24 (c 37 +ₑ c 34)]⟩
  gate := 0
  sends := [record 3 0 13 9, record 3 0 22 9, request 33 0 [c 40, c 10],
    request 8 0 [c 40, c 34, c 13]]

def keep : Layout where
  rule := ⟨111, 35, [13, 28, 10, 25, 13],
    [.split (c 0) (c 25) 26 27, equalWhen 0 14 (k 1)]⟩
  gate := 0
  sends := [record 3 0 13 9, request 33 0 [c 28, c 10]]

def app : Layout where
  rule := ⟨119, 68, [22, 61, 19, 58, 31],
    [.split (c 0) (c 58) 59 60,
      equalWhen 0 23 (k 4), equalWhen 0 24 (c 40), equalWhen 0 25 (c 1),
      equalWhen 0 32 (k 4), equalWhen 0 33 (c 49), equalWhen 0 34 (c 10)]⟩
  gate := 0
  sends := [record 3 0 22 9, record 3 0 31 9, request 33 0 [c 61, c 19],
    request 11 0 [c 40, c 61, c 19, c 58, c 49],
    request 11 0 [c 1, c 61, c 19, c 58, c 10]]

def binder (pi : Bool) : Layout where
  rule := ⟨if pi then 121 else 120, 68, [40, 61, 37, 58, 49],
    [.split (c 0) (c 58) 59 60,
      equalWhen 0 41 (k (if pi then 6 else 5)), equalWhen 0 42 (c 1), equalWhen 0 43 (c 19),
      equalWhen 0 50 (k (if pi then 6 else 5)), equalWhen 0 51 (c 10), equalWhen 0 52 (c 28)]⟩
  gate := 0
  sends := [record 3 0 40 9, record 3 0 49 9, request 33 0 [c 61, c 37],
    request 11 0 [c 1, c 61, c 37, c 58, c 10],
    request 11 0 [c 19, c 61, c 37, k 1 +ₑ c 58, c 28]]

def projection : Layout where
  rule := ⟨209, 80, [30, 54, 27, 51, 39],
    [.split (c 1) (c 51) 52 53,
      equalWhen 1 31 (k 8), equalWhen 1 32 (c 3), equalWhen 1 33 (c 48), equalWhen 1 34 (c 61),
      equalWhen 1 40 (k 8), equalWhen 1 41 (c 3), equalWhen 1 42 (c 48), equalWhen 1 43 (c 70)]⟩
  gate := 1
  sends := [record 3 1 30 9, record 3 1 39 9, request 33 1 [c 54, c 27],
    request 11 1 [c 61, c 54, c 27, c 51, c 70]]

def letE : Layout where
  rule := ⟨210, 89, [42, 63, 39, 60, 51],
    [.split (c 1) (c 60) 61 62,
      equalWhen 1 43 (k 7), equalWhen 1 44 (c 3), equalWhen 1 45 (c 70), equalWhen 1 46 (c 21),
      equalWhen 1 52 (k 7), equalWhen 1 53 (c 12), equalWhen 1 54 (c 79), equalWhen 1 55 (c 30)]⟩
  gate := 1
  sends := [record 3 1 42 9, record 3 1 51 9, request 33 1 [c 63, c 39],
    request 11 1 [c 3, c 63, c 39, c 60, c 12], request 11 1 [c 70, c 63, c 39, c 60, c 79],
    request 11 1 [c 21, c 63, c 39, k 1 +ₑ c 60, c 30]]

def layouts : List Layout := [skip, hit, keep, app, binder false, binder true, projection, letE]

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 33 [scope] && checkBus key 11 layouts && Arrays.checkGet key

#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Abstraction
