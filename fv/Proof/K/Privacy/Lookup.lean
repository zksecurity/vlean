import Proof.K.Privacy.Inventory

/-! Recover the row supplying a privacy flag, and read its bit constraint. -/

set_option autoImplicit false
namespace VLean.K.Privacy
open Swirl Stores Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Source.matches_at {s : Source} {a : Air} (checked : checkInventory key = true)
    (airAt : key.circuit.airs[s.store.air]? = some a) : s.matches a = true := by
  simpa only [airAt, Option.any_some] using
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 s s.listed

theorem Source.checkedRow (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {s : Source} {trace : Trace} {j : Nat} {id : F}
    {fields : List F} (found : ReadAt traces s.store trace j id fields) :
    Checked events s.requirements (frameAt trace #[] j) := by
  apply batch.checkedStore s.current _ found
  cases airAt : key.circuit.airs[s.store.air]? with
  | none =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 s s.listed
    simp [airAt] at h
  | some a =>
    have h := s.matches_at checked airAt
    simpa only [Option.any_some] using
      (Bool.and_eq_true_iff.mp h).2

private theorem route {a : Air} {it : Interaction} (checked : checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : it ∈ a.interactions)
    (bus : it.bus = 127 ∨ it.bus = 128) :
    Range.requestCountBit a.zeros it.count = true ∨
      ∃ s : Source, a.id = s.store.air ∧ it = s.provider := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 a airMem)
    it registered
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  rcases h with (other | bit) | ⟨s, _, atAir, provider⟩
  · exact (bus.elim other.1 other.2).elim
  · exact .inl bit
  · exact .inr ⟨s, atAir, provider⟩

private theorem index_total (s : Source) (p : Array F) (r : Frame) :
    total p r s.store.indexExpr = s.store.index (cell r.cur 1) := by
  cases s with
  | slot => rfl
  | expr arity => fin_cases arity <;> simp [Source.store, Store.indexExpr, Store.index, total, show ofNat 0 = 0 from rfl]

/-- A unit request on either privacy bus recovers a live row at that
identifier, with the exact privacy field requested. -/
theorem lookup (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {id flag : F}
    (busKind : bus = 127 ∨ bus = 128) (sent : ((bus, [id, flag]), (1 : F)) ∈ events) :
    ∃ (s : Source) (trace : Trace) (j : Nat), s.bus = bus ∧
      ReadAt traces s.store trace j id (s.store.fields (frameAt trace #[] j).cur) ∧
      cell (frameAt trace #[] j).cur s.flag = flag := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus
      (by rcases busKind with rfl | rfl <;> decide) sent
  obtain ⟨i, a, trace, pv, j, out, it, airAt, traceAt, _, inBounds, accepted, registered, eq⟩ :=
    event_origin batch.evaluation matched
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params (frameAt trace pv j) it.count = count := congrArg Prod.snd eq
  have zeros := (row_total accepted).1
  rcases route checked (List.mem_of_getElem? airAt) registered (busEq ▸ busKind) with
    bit | ⟨s, atAir, rfl⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [countEq] at bit
    exact (bit.elim notZero notOne).elim
  · have iEq := (HeightLimit.covers_at cover airAt).1.symm.trans atAir
    subst i
    have check := s.matches_at checked airAt
    have offMem : off s.mult ∈ a.zeros := by
      simp only [Source.matches, Bool.and_eq_true, decide_eq_true_eq] at check
      exact check.1.2
    have nz : cell (frameAt trace pv j).cur s.mult ≠ 0 := by
      intro zero
      change -cell (frameAt trace pv j).cur s.mult = count at countEq
      rw [zero] at countEq
      exact notZero countEq.symm
    have live := live_of_off (zeros _ offMem) nz
    have msg := congrArg (fun e : Event => e.1.2) eq
    simp only [emit, Source.provider, List.map_cons, List.map_nil, index_total, total,
      List.cons.injEq, and_true] at msg
    exact ⟨s, trace, j, busEq, ⟨traceAt, inBounds, live, msg.1.symm, rfl⟩, msg.2⟩

/-- Every flag requested on either privacy bus is a bit. -/
theorem unit_bit (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {id flag : F}
    (busKind : bus = 127 ∨ bus = 128) (sent : ((bus, [id, flag]), (1 : F)) ∈ events) :
    flag = 0 ∨ flag = 1 := by
  obtain ⟨s, trace, j, _, found, same⟩ := lookup batch checked busKind sent
  have h := s.checkedRow batch checked found
  have bit := h.zeroAt (poly := s.bitPoly) (by simp [Source.requirements])
  simp only [Source.bitPoly, total, h.live, Fin.one_mul, same] at bit
  exact babyBear_bit _ bit

end VLean.K.Privacy
