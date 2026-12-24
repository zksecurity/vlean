import Proof.K.Literals.Rows

set_option autoImplicit false
set_option maxRecDepth 30000
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)
local notation "c" => Swirl.Expr.cur

private theorem chunk_route {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true)
    (air : a ∈ key.circuit.airs) (reg : it ∈ a.interactions) (bus : it.bus = 93) :
    (a.id = Site.chunk.air ∧ it = chunkProvider) ∨
    ∃ s : Site, a.id = s.air ∧ it = s.chunkRequest ∧ Range.requestCountBit a.zeros it.count = true := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have route := List.all_eq_true.mp (List.all_eq_true.mp inv a air) it reg
  simp only [bus, beq_self_eq_true, ite_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at route
  rcases route with provide | consume
  · exact .inl provide
  · obtain ⟨s, _, h⟩ := List.any_eq_true.mp consume
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr ⟨s, h.1.1, h.1.2, h.2⟩

private theorem active_at {params : Array F} {a : Air} {r : Frame} {out : List Event}
    {s : Site} (shape : s.check a = true) (accepted : row a params r = some out)
    (nonzero : cell r.cur 0 ≠ 0) : cell r.cur 0 = 1 := by
  have z := (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp shape).1 _ (show columnBit 0 ∈ s.requirements by simp [Site.requirements])))
  change cell r.cur 0 * ((-1 : F) + cell r.cur 0) = 0 at z
  have h := ((babyBear_mul_eq_zero _ _).mp z).resolve_left nonzero
  grind

theorem chunk_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {msg : Digest} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : ((93, msg), (1 : F)) ∈ events) :
    ∃ a r out, Active key params events .chunk a r out ∧
      [cell r.cur 1, cell r.cur 15] ++ rowDigest r 250 ++ rowDigest r 266 = msg := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide : 93 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases chunk_route checked (List.mem_of_getElem? airAt) reg
    (congrArg (fun e : Event => e.1.1) eq) with ⟨atId, rfl⟩ | ⟨_, _, _, bit⟩
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans atId
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    let r := frameAt trace pv j
    have count : -cell r.cur 0 = m := congrArg Prod.snd eq
    have on := active_at (row_check checked airAt) accepted (by
      intro off
      apply nonzero
      rw [off] at count
      exact count.symm)
    have msgEq := congrArg (fun e : Event => e.1.2) eq
    refine ⟨a, r, out, ⟨airAt, accepted, included, on⟩, ?_⟩
    simpa only [emit, chunkProvider, request, List.map_append, List.map_cons, List.map_nil,
      total, total_rowCols] using msgEq
  · have h := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at h
    exact (h.elim nonzero notOne).elim

private def flipCount (e : Event) : Event := (e.1, -e.2)

private theorem net_flip (events : List Event) (key : Key) :
    net (events.map flipCount) key = -net events key := by
  induction events with
  | nil => simp [net]
  | cons e rest ih =>
    rw [List.map_cons, net_cons, net_cons, ih]
    by_cases h : e.1 = key <;> simp only [flipCount, h, ite_true, ite_false] <;> grind

/-- An active fixed chunk provider must have a consuming request in the same batch. -/
theorem consumer_of_chunk {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {msg : Digest} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (provided : ((93, msg), (-1 : F)) ∈ events) :
    ∃ s a r out, Active key params events s a r out ∧
      total params r s.chunkRequest.count = 1 ∧
      s.chunkRequest.message.map (total params r) = msg := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have flipped : Balanced (events.map flipCount ++ boundary.map flipCount) := by
    intro b
    rw [← List.map_append, net_flip, balanced b]
    simp
  have provided' : ((93, msg), (1 : F)) ∈ events.map flipCount := by
    exact List.mem_map.mpr ⟨_, provided, by simp [flipCount]⟩
  obtain ⟨m, hm, nonzero, notOne⟩ := Stores.match_local flipped
    (by simpa using Generated.event_bound layout batch.evaluation)
    (by
      intro e he
      obtain ⟨orig, origMem, rfl⟩ := List.mem_map.mp he
      exact boundaryBus orig origMem) (by decide : 93 ≠ 2) provided'
  obtain ⟨orig, origMem, flippedEq⟩ := List.mem_map.mp hm
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation origMem
  let r := frameAt trace pv j
  have emitEq : flipCount (emit params r it) = ((93, msg), m) := (congrArg flipCount eq).trans flippedEq
  rcases chunk_route checked (List.mem_of_getElem? airAt) reg
    (congrArg (fun e : Event => e.1.1) emitEq) with ⟨idAt, rfl⟩ | ⟨s, idAt, rfl, bit⟩
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    have count : -(-cell r.cur 0) = m := congrArg Prod.snd emitEq
    have active := active_at (row_check checked airAt) accepted (by
      intro off
      apply nonzero
      rw [off] at count
      exact count.symm)
    have one : m = 1 := by grind
    exact (notOne one).elim
  · have en := (Range.requestCountBit_sound bit (row_total accepted).1).resolve_left (by
      intro off
      have count : -total params r s.chunkRequest.count = m := congrArg Prod.snd emitEq
      rw [off] at count
      exact nonzero count.symm)
    have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    have shape := row_check checked airAt
    have on : cell r.cur 0 = 1 := by
      apply active_at shape accepted
      intro off
      cases s
      · have prod := (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp shape).1 _
          (show Requirement.zero (.sub (.mul live (c 211)) (c 212)) ∈ Site.header.requirements by
            simp [Site.requirements, live, Expressions.zeroTest])))
        change cell r.cur 0 * cell r.cur 211 - cell r.cur 212 = 0 at prod
        change cell r.cur 212 = 1 at en
        rw [off, en] at prod
        exact (by decide : (0 : F) * 0 - 1 ≠ 0) (by simpa only [Fin.zero_mul] using prod)
      · have prod := (row_total accepted).1 _ (of_decide_eq_true (List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp shape).1 _
          (show Requirement.zero (.sub (.mul live (c 247)) (c 249)) ∈ Site.chunk.requirements by
            simp [Site.requirements, live, Expressions.zeroTest])))
        change cell r.cur 0 * cell r.cur 247 - cell r.cur 249 = 0 at prod
        change total params r (minus live (c 249)) = 1 at en
        rw [total_minus] at en
        change cell r.cur 0 - cell r.cur 249 = 1 at en
        grind
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    exact ⟨s, a, r, out, ⟨airAt, accepted, included, on⟩, en, congrArg (fun e : Event => e.1.2) emitEq⟩

end VLean.K.Literals
