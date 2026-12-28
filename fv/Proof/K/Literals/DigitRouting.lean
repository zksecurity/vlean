import Proof.K.Literals.Forward

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Literals
open Swirl J0 Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private theorem digit_route {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true)
    (air : a ∈ key.circuit.airs) (reg : it ∈ a.interactions) {natural : Bool}
    (bus : it.bus = (if natural then 95 else 115)) :
    Range.requestCountBit a.zeros it.count = true ∨
      ∃ (s : Site) (i : Nat), a.id = s.air ∧ i < s.width ∧ it = s.digitProvider natural i := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have route := List.all_eq_true.mp (List.all_eq_true.mp inv a air) it reg
  have routes : (it.weight == 1 && Range.requestCountBit a.zeros it.count) = true ∨
      (sites.any fun s => a.id == s.air && (List.range s.width).any (fun j =>
        it == s.digitProvider true j || it == s.digitProvider false j)) = true := by
    cases natural <;> simpa only [bus, Bool.false_eq_true, Nat.reduceBEq, ite_true, ite_false, beq_self_eq_true,
      Bool.false_or, Bool.or_true, Bool.true_or, Bool.or_eq_true] using route
  rcases routes with request | provide
  · exact .inl (Bool.and_eq_true_iff.mp request).2
  · obtain ⟨s, _, h⟩ := List.any_eq_true.mp provide
    obtain ⟨airId, hit⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i, within, provider⟩ := List.any_eq_true.mp hit
    simp only [Bool.or_eq_true, beq_iff_eq] at provider
    refine .inr ⟨s, i, beq_iff_eq.mp airId, List.mem_range.mp within, ?_⟩
    cases natural <;> rcases provider with rfl | rfl
    · exact (by decide : (95 : Nat) ≠ 115) bus |>.elim
    · rfl
    · rfl
    · exact (by decide : (115 : Nat) ≠ 95) bus |>.elim

private theorem digit_live {key : OracleCircuit} {params : Array F} {a : Air}
    {r : Frame} {out : List Event} {s : Site} {i : Nat} {natural : Bool}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[s.air]? = some a)
    (accepted : row a params r = some out) (hi : i < s.width)
    (nonzero : cell r.cur (s.digitCol i + if natural then 26 else 25) ≠ 0) :
    cell r.cur 0 = 1 := by
  have shape := row_check checked airAt
  have zero {poly : Swirl.Expr} (mem : Requirement.zero poly ∈ s.digitRequirements i) :
      total params r poly = 0 := by
    have digit := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, mem⟩
    have present : Requirement.zero poly ∈ s.requirements := by
      simp only [Site.requirements, List.mem_append, List.mem_cons]
      tauto
    exact (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp shape).1 _ present))
  apply active_at shape accepted
  intro off
  let d := s.digitCol i
  have used := zero (poly := (live *ₑ c (d+1)) -ₑ c (d+2))
    (by simp [Site.digitRequirements, Expressions.zeroTest, d])
  have natGate := zero (poly := (c (d+2) *ₑ c 10) -ₑ c (d+9))
    (by simp [Site.digitRequirements, Expressions.zeroTest, d])
  have natOff := zero (poly := minus (k 1) (c (d+9)) *ₑ c (d+26))
    (by simp [Site.digitRequirements, Expressions.zeroTest, d])
  have strOff := zero (poly := (minus (k 1) (c (d+2)) +ₑ c (d+9)) *ₑ c (d+25))
    (by simp [Site.digitRequirements, Expressions.zeroTest, d])
  simp only [total_minus, live, total, off, Fin.zero_mul] at used natGate natOff strOff
  change cell r.cur (d + if natural then 26 else 25) ≠ 0 at nonzero
  cases natural <;> simp only [Bool.false_eq_true, ite_false, ite_true] at nonzero <;> grind

/-- Identify the actual provider of a unit NatDigit or StringScalar request. -/
theorem digit_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id pos value : F} {natural : Bool} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (sent : (((if natural then 95 else 115), [id, pos, value]), (1 : F)) ∈ events) :
    ∃ (s : Site) (a : Air) (r : Frame) (out : List Event) (i : Nat), Active key params events s a r out ∧ i < s.width ∧
      id = cell r.cur 1 ∧ cell r.cur 2 = (if natural then 9 else 10) ∧
      pos.val = s.start r + i ∧ pos.val < (cell r.cur 3).val ∧ value = cell r.cur (s.digitCol i) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by cases natural <;> decide) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases digit_route checked (List.mem_of_getElem? airAt) reg
    (congrArg (fun e : Event => e.1.1) eq) with bit | ⟨s, i, airId, hi, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim nonzero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans airId
    subst index
    let r := frameAt trace pv j
    have count : -cell r.cur (s.digitCol i + if natural then 26 else 25) = m := congrArg Prod.snd eq
    have mult : cell r.cur (s.digitCol i + if natural then 26 else 25) ≠ 0 := by
      intro off
      rw [off] at count
      exact nonzero count.symm
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have h : Active key params events s a r out :=
      ⟨airAt, accepted, included, digit_live checked airAt accepted hi mult⟩
    have msg := congrArg (fun e : Event => e.1.2) eq
    change [cell r.cur 1, total params r (s.position i), cell r.cur (s.digitCol i)] =
      [id, pos, value] at msg
    obtain ⟨idEq, posEq, valueEq⟩ := by simpa only [List.cons.injEq, and_true] using msg
    have small := h.countBound batch checked exprChecked
    have startSmall : s.start r < 2 ^ 28 := by
      cases s
      · change 0 < 2 ^ 28
        decide
      · exact (h.chunkBounds checked batch.bounds small).1
    have facts := (h.digitFacts checked batch.bounds startSmall small hi).2 natural mult
    exact ⟨s, a, r, out, i, h, hi, idEq.symm, facts.2,
      (congrArg Fin.val posEq.symm).trans (position_val hi startSmall),
      (congrArg Fin.val posEq.symm).trans_lt ((position_val (params := params) hi startSmall).symm ▸ facts.1),
      valueEq.symm⟩

end VLean.K.Literals
