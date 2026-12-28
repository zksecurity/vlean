import Proof.K.Literals.Bounded.Layout

/-! Bus 101 comes from the natural branch of AIR 86 (literal_hash in
crates/vlean-circuit/src/literal.rs). Other AIRs may only request it. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatWords
open Swirl Expressions
open Literals (Active Site)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def provider : Interaction := ⟨101, [c 1, c 31], .neg (c 40), 0⟩

private def providerOff : Swirl.Expr := Literals.minus (k 1) (c 14) *ₑ c 40

private def checkRoutes (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun i =>
    i.bus != 101 ||
    (i.weight == 1 && Range.requestCountBit a.zeros i.count) ||
    (a.id == Site.header.air && i == provider)

def checkInventory (key : OracleCircuit) : Bool :=
  Literals.Bounded.checkInventory key && checkRoutes key &&
    (key.circuit.airs[Site.header.air]?).any fun a =>
      a.interactions.contains provider && a.zeros.contains providerOff

/-- Balance determines the literal header and its word-count column. -/
theorem header_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {id w : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (literals : Literals.checkInventory key = true)
    (sent : ((101, [id, w]), (1 : F)) ∈ events) :
    ∃ a r out, Active key params events .header a r out ∧ cell r.cur 1 = id ∧
      cell r.cur 31 = w ∧ cell r.cur 2 = 9 ∧ cell r.cur 14 = 1 := by
  obtain ⟨checks, headerCheck⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bounded, routes⟩ := Bool.and_eq_true_iff.mp checks
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide : 101 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have bus : it.bus = 101 := congrArg (fun e : Event => e.1.1) eq
  have route := List.all_eq_true.mp (List.all_eq_true.mp routes a (List.mem_of_getElem? airAt)) it reg
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at route
  rcases route with ⟨_, bit⟩ | ⟨airId, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim nonzero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans airId
    subst index
    let r := frameAt trace pv j
    have count : -cell r.cur 40 = m := congrArg Prod.snd eq
    have mult : cell r.cur 40 ≠ 0 := by
      intro off
      rw [off] at count
      exact nonzero count.symm
    rw [airAt, Option.any_some] at headerCheck
    have off := (row_total accepted).1 providerOff
      (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp headerCheck).2)
    simp only [providerOff, Literals.total_minus, total] at off
    have natural : cell r.cur 14 = 1 := by
      have eq := ((babyBear_mul_eq_zero _ _).mp off).resolve_right mult
      grind
    have gate := Literals.Bounded.zero_at (Literals.Bounded.header_check bounded airAt) accepted
      (poly := Literals.Bounded.naturalGate) (by simp [Literals.Bounded.requirements])
    change cell r.cur 0 * cell r.cur 10 - cell r.cur 14 = 0 at gate
    rw [natural] at gate
    have live : cell r.cur 0 = 1 :=
      Literals.active_at (Literals.row_check literals airAt) accepted (by
        intro dead
        simp [dead] at gate)
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have h : Active key params events .header a r out := ⟨airAt, accepted, included, live⟩
    have hNat : cell r.cur 10 = 1 := by
      simp only [live, Fin.one_mul] at gate
      grind
    have tag : cell r.cur 2 = 9 := by
      rcases h.kind literals with nat | str
      · exact nat.1
      · exact (by simpa [hNat] using str.2.1 : False).elim
    have msg : [cell r.cur 1, cell r.cur 31] = [id, w] := congrArg (fun e : Event => e.1.2) eq
    exact ⟨a, r, out, h, (List.cons.inj msg).1, (List.cons.inj (List.cons.inj msg).2).1,
      tag, natural⟩

end VLean.K.Judgment.NatWords
