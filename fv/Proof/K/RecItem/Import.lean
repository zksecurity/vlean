import Proof.K.RecItem.Digest
import Proof.K.Slot.RecChain

/-! Follow a rule-chain provider forward to the import opening that consumes it.
Bus 40 providers have multiplicity minus one, including when their bus 82
multiplicity is zero. -/

set_option autoImplicit false
namespace VLean.K.RecItem
open Swirl J0 Expressions ExportCore
local notation "c" => Swirl.Expr.cur

private theorem net_disjoint {events : List Event} {key : Key}
    (other : ∀ e ∈ events, e.1 ≠ key) : net events key = 0 := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    rw [net_cons, ite_eq_right (other _ List.mem_cons_self),
      ih (fun x mem => other x (List.mem_cons_of_mem _ mem))]
    rfl

private theorem net_filter_key (events : List Event) (key : Key) :
    net (events.filter fun e => decide (e.1 = key)) key = net events key := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases same : e.1 = key <;> simp [same, net_cons, ih]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {log : Log}

theorem receive_local (batch : Batch key params pvs heights traces events)
    {bus : Nat} {message : List F} (internal : bus ≠ 2)
    (provided : ((bus, message), (-1 : F)) ∈ events) :
    ∃ m : F, ((bus, message), m) ∈ events ∧ m ≠ 0 ∧ m ≠ -1 := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  let msg : Key := (bus, message)
  let own := events.filter fun e => decide (e.1 = msg)
  have noBoundary : net boundary msg = 0 := net_disjoint fun e mem eq => by
    have := boundaryBus e mem
    rw [eq] at this
    exact internal this
  have localBalance : Balanced own := by
    intro k
    by_cases eq : k = msg
    · subst k
      have z := balanced msg
      rw [net_append, noBoundary, Fin.add_zero] at z
      exact (net_filter_key events msg).trans z
    · apply net_disjoint
      intro e mem eEq
      exact eq (eEq.symm.trans (of_decide_eq_true (List.mem_filter.mp mem).2))
  have bound := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
    batch.evaluation
  have small : own.length < 2013265921 := (List.length_filter_le _ events).trans_lt bound
  have recv : (msg, (-1 : F)) ∈ own := List.mem_filter.mpr ⟨provided, by simp⟩
  obtain ⟨m, mem, nz, nn⟩ := localBalance.match_receive small recv
  exact ⟨m, (List.mem_filter.mp mem).1, nz, nn⟩

def importRoute : Route :=
  ⟨56, 21, 41, 1, 145, 0, .chain 18 (.row 34) (.row 50) (.row 42) 119⟩

def importPlan : Slot.Interface.Plan :=
  ⟨95, 70, [c 68,c 71,c 74,c 77,c 80,c 81]⟩

def checkImport (a : Air) : Bool :=
  Compression.countBit a.zeros (c 0) &&
  importPlan.check a &&
  a.interactions.contains (Slot.importRequest importRoute) &&
  importRoute.compressions.all (fun reg => decide (a.interactions[reg.1]? = some reg.2)) &&
  a.interactions.any (Slot.tiesSlot a importRoute)

def checkChain (key : OracleCircuit) : Bool :=
  Slot.RecChain.checkInventory key &&
  key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != 40 ||
    (Slot.RecChain.checkAir a && a.interactions.contains Slot.RecChain.provider &&
      (it == Slot.RecChain.provider || it == Slot.RecChain.previous)) ||
    (a.id == 56 && it == Slot.Interface.recRequest && checkImport a)

theorem sent_of_row {it : Interaction}
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (mem : it ∈ a.interactions) (on : total params r it.count = 1) :
    ((it.bus, it.message.map (total params r)), (1 : F)) ∈ events := by
  simpa only [emit, on] using included _ (L.row_emit accepted mem)

private theorem message_eq {i j n m : F} {s t u v : Digest}
    (len : s.length = 8) (len' : u.length = 8)
    (eq : [i,n] ++ s ++ t = [j,m] ++ u ++ v) :
    i = j ∧ n = m ∧ s = u ∧ t = v := by
  obtain ⟨front, last⟩ := List.append_inj eq (by simp [len, len'])
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at front
  exact ⟨front.1, front.2.1, front.2.2, last⟩

open private next_logged from Proof.K.Slot.RecChain

/-- The selected chain row supplies the nonempty earlier ending in this rule. -/
theorem chainLink (compress : UnitCompressLogged log events)
    (checked : Checked events Slot.RecChain.requirements r)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (start : Address.tied a (c 23) (Limbs.row 13).exprs (Limbs.row 5).exprs = true)
    (step : Address.tied a Slot.RecChain.more (Limbs.row 13).exprs (Limbs.row 40).exprs = true)
    (prev : Slot.RecChain.previous ∈ a.interactions)
    (call : Slot.RecChain.compression ∈ a.interactions)
    (active : total params r Slot.RecChain.more = 1) :
    (cell r.cur 2).val < 2 ^ 28 ∧
    (-1 + cell r.cur 2).val + 1 = (cell r.cur 2).val ∧
    ((40, [cell r.cur 1, -1 + cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 24),
      (1 : F)) ∈ events ∧
    (⟨rowDigest r 24, rowDigest r 32, rowDigest r 13⟩ : Call) ∈ log := by
  have test := checked.zeroTestAt (gate := c 0) (value := c 2) (bit := 21) (inverse := 22)
    (fun _ mem => List.mem_append_left _ mem) checked.live
  have product := checked.zeroAt (poly := .sub (.mul (c 0) (c 21)) (c 23)) (by decide)
  have size := checked.splitAt (gate := c 0) (value := c 2) (lo := 3) (hi := 4)
    (by decide) checked.live
  simp only [total, checked.live, Fin.one_mul] at product test size
  have pos : cell r.cur 2 ≠ 0 := by
    intro z
    have first := test.1 z
    simp only [Slot.RecChain.more, total, checked.live] at active
    grind
  have positive : 0 < (cell r.cur 2).val := Nat.pos_of_ne_zero (fun eq => pos (Fin.ext eq))
  have pred : (-1 + cell r.cur 2).val = (cell r.cur 2).val - 1 := by
    rw [← valPred size test, test.2 pos]
    congr 1
  refine ⟨size, by omega, ?_, next_logged ⟨accepted, included, checked, start, step, prev, call⟩
    compress active⟩
  simpa only [Slot.RecChain.previous, List.map_append, List.map_cons, List.map_nil, total,
    Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using sent_of_row accepted included prev active

end VLean.K.RecItem

namespace VLean.K.RecItem
open Swirl J0 Expressions ExportCore
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {log : Log}

theorem chainRow (batch : Batch key params pvs heights traces events)
    (compress : UnitCompressLogged log events)
    (inv : Slot.RecChain.checkAir a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (nonzero : total params r Slot.RecChain.more ≠ 0) :
    (cell r.cur 2).val < 2 ^ 28 ∧
    (-1 + cell r.cur 2).val + 1 = (cell r.cur 2).val ∧
    cell r.cur 0 = 1 ∧
    ((40, [cell r.cur 1, -1 + cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 24),
      (1 : F)) ∈ events ∧
    (⟨rowDigest r 24, rowDigest r 32, rowDigest r 13⟩ : Call) ∈ log := by
  simp only [Slot.RecChain.checkAir, Bool.and_eq_true, List.contains_iff_mem] at inv
  obtain ⟨⟨⟨⟨⟨⟨_, bit⟩, checks⟩, start⟩, step⟩, prev⟩, call⟩ := inv
  have live : cell r.cur 0 = 1 := by
    rcases Compression.countBit_sound bit (row_total accepted).1 with zero | one
    · have product := (row_total accepted).1 _ (List.contains_iff_mem.mp
        (List.all_eq_true.mp checks (.zero (.sub (.mul (c 0) (c 21)) (c 23)))
          (by decide)))
      simp only [total, Slot.RecChain.more] at nonzero product zero
      grind
    · exact one
  have facts : Checked events Slot.RecChain.requirements r :=
    .of_row batch.bounds accepted included live (by decide) checks rfl
  have product := facts.zeroAt (poly := .sub (.mul (c 0) (c 21)) (c 23)) (by decide)
  have test := facts.zeroTestAt (gate := c 0) (value := c 2) (bit := 21) (inverse := 22)
    (fun _ mem => List.mem_append_left _ mem) live
  have active : total params r Slot.RecChain.more = 1 := by
    simp only [total, live, Fin.one_mul] at product test
    simp only [Slot.RecChain.more, total, live] at nonzero ⊢
    by_cases z : cell r.cur 2 = 0
    · have first := test.1 z
      grind
    · have later := test.2 z
      grind
  obtain ⟨size, pred, prior, logged⟩ :=
    chainLink compress facts
      accepted included start step prev call active
  exact ⟨size, pred, live, prior, logged⟩

private theorem next_of_receive (batch : Batch key params pvs heights traces events)
    (guard : checkChain key = true) (compress : UnitCompressLogged log events)
    {i n : F} {seed finish : Digest} (len : seed.length = 8)
    (sent : ((40, [i,n] ++ seed ++ finish), (-1 : F)) ∈ events) :
    (∃ a r out, row a params r = some out ∧ (∀ e ∈ out, e ∈ events) ∧
      checkImport a = true ∧ cell r.cur 0 = 1 ∧ cell r.cur 1 = i ∧
      cell r.cur 81 = n ∧ rowDigest r 111 = seed ∧ rowDigest r 84 = finish) ∨
    (∃ n' rule next, n.val + 1 = n'.val ∧ next.length = 8 ∧
      (⟨finish, rule, next⟩ : Call) ∈ log ∧
      ((40, [i,n'] ++ seed ++ next), (-1 : F)) ∈ events) := by
  obtain ⟨m, hm, nz, nn⟩ := receive_local batch (by decide) sent
  obtain ⟨_, a, t, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  let r := frameAt t pv j
  have inv := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp guard).2
    a (List.mem_of_getElem? airAt)) it reg
  have bus : it.bus = 40 := congrArg (fun e : Event => e.1.1) eq
  have mass : total params r it.count = m := congrArg Prod.snd eq
  have msg : it.message.map (total params r) = [i,n] ++ seed ++ finish :=
    congrArg (fun e : Event => e.1.2) eq
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem] at inv
  rcases inv with ⟨⟨layout, provider⟩, rfl | rfl⟩ | ⟨⟨_, rfl⟩, checked⟩
  · have bit : Compression.countBit a.zeros (c 0) = true := by
      simp only [Slot.RecChain.checkAir, Bool.and_eq_true] at layout
      exact layout.1.1.1.1.1.2
    rcases Compression.countBit_sound bit (row_total accepted).1 with zero | one
    · change -cell r.cur 0 = m at mass
      exact (nz (by rw [← mass, show cell r.cur 0 = 0 from zero]; rfl)).elim
    · change -cell r.cur 0 = m at mass
      exact (nn (by rw [← mass, show cell r.cur 0 = 1 from one])).elim
  · obtain ⟨_, pred, live, _, call⟩ :=
      chainRow batch compress layout accepted included (fun z => nz (mass.symm.trans z))
    have parts : [cell r.cur 1, -1 + cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 24 =
        [i,n] ++ seed ++ finish := by
      simpa only [Slot.RecChain.previous, List.map_append, List.map_cons, List.map_nil, total,
        Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using msg
    obtain ⟨slot, index, sameSeed, sameFinish⟩ := message_eq (by simp [rowDigest]) len parts
    refine .inr ⟨cell r.cur 2, rowDigest r 32, rowDigest r 13, index ▸ pred,
      by simp [rowDigest], ?_, ?_⟩
    · rwa [sameFinish] at call
    · have emitProvider : ((40, [cell r.cur 1, cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 13),
          (-1 : F)) ∈ events := by
        simpa only [emit, Slot.RecChain.provider, List.map_append, List.map_cons, List.map_nil,
          total, Limbs.exprs, rowDigest, List.map_map, Function.comp_def, live] using
          included _ (L.row_emit accepted provider)
      rwa [slot, sameSeed] at emitProvider
  · have bit : Compression.countBit a.zeros (c 0) = true := by
      simp only [checkImport, Bool.and_eq_true] at checked
      exact checked.1.1.1.1
    have live : cell r.cur 0 = 1 := by
      rcases Compression.countBit_sound bit (row_total accepted).1 with zero | one
      · exact (nz (mass.symm.trans zero)).elim
      · exact one
    have parts : [cell r.cur 1, cell r.cur 81] ++ rowDigest r 111 ++ rowDigest r 84 =
        [i,n] ++ seed ++ finish := by
      simpa only [Slot.Interface.recRequest, List.map_append, List.map_cons, List.map_nil, total,
        Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using msg
    obtain ⟨slot, count, hs, hf⟩ := message_eq (by simp [rowDigest]) len parts
    exact .inl ⟨a, r, out, accepted, included, checked, live, slot, count, hs, hf⟩

end VLean.K.RecItem

namespace VLean.K.RecItem
open Swirl J0 Expressions ExportCore

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

private theorem reaches_import (batch : Batch key params pvs heights traces events)
    (guard : checkChain key = true) (compress : UnitCompressLogged log events)
    {i n : F} {seed finish : Digest} (len : seed.length = 8)
    (sent : ((40, [i,n] ++ seed ++ finish), (-1 : F)) ∈ events) :
    ∃ a r out tail, row a params r = some out ∧ (∀ e ∈ out, e ∈ events) ∧
      checkImport a = true ∧ cell r.cur 0 = 1 ∧ cell r.cur 1 = i ∧
      (cell r.cur 81).val = n.val + tail.length ∧
      rowDigest r 111 = seed ∧ Absorb log finish tail (rowDigest r 84) := by
  generalize remaining : 2013265921 - n.val = k
  induction k using Nat.strong_induction_on generalizing n finish with
  | ind k ih =>
    rcases next_of_receive batch guard compress len sent with
      ⟨a, r, out, accepted, included, checked, on, slot, count, hs, hf⟩ |
      ⟨next, rule, state, grows, _, call, provided⟩
    · exact ⟨a, r, out, [], accepted, included, checked, on, slot,
        by simp [count], hs, hf ▸ .done⟩
    · have bound := next.isLt
      have smaller : 2013265921 - next.val < k := by omega
      obtain ⟨a, r, out, tail, accepted, included, checked, on, slot, count, hs, chain⟩ :=
        ih _ smaller provided rfl
      refine ⟨a, r, out, rule :: tail, accepted, included, checked, on, slot, ?_, hs,
        .step call chain⟩
      simp only [List.length_cons]
      omega

/-- An indexed rule in the actual INFO opening of a backed import. -/
structure Imported (log : Log) (valid : Entry → Prop) (address : Digest) (index : Nat)
    (digest : Digest) : Prop where
  entry : ∃ e : Entry, valid e ∧ e.address = address ∧
    ∃ arity fields name type rules, fields.length = 6 ∧ fields[5]? = some (Swirl.ofNat rules.length) ∧
      Absorb log zero ((70 :: arity :: fields) :: name :: type :: rules) e.info ∧
      rules[index]? = some digest

open private initial_logged from Proof.K.Slot.Interface
open private row_logged from Proof.K.Point.Opening

theorem imported_of_link (batch : Batch key params pvs heights traces events)
    {arena : Nat → Vector F 8} {valid : Entry → Prop}
    (guard : checkChain key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (imports : ImportsBacked log valid events)
    {i index n : F} {seed before digest finish : Digest} (len : seed.length = 8)
    (count : index.val + 1 = n.val)
    (prior : ((40, [i,index] ++ seed ++ before), (1 : F)) ∈ events)
    (link : (⟨before, digest, finish⟩ : Call) ∈ log)
    (provided : ((40, [i,n] ++ seed ++ finish), (-1 : F)) ∈ events) :
    Imported log valid (Address.read traces i) index.val digest := by
  obtain ⟨earlier, opened, size⟩ := Slot.RecChain.suffix batch
    (Bool.and_eq_true_iff.mp guard).1 compress len prior
  obtain ⟨a, r, out, tail, accepted, included, checked, on, slot, full, hs, rest⟩ :=
    reaches_import batch guard compress len provided
  simp only [checkImport, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, plan⟩, pull⟩, core⟩, tied⟩ := checked
  let e := importRoute.entry params r
  have source : ((41, i :: importRoute.output.read params r), (1 : F)) ∈ events := by
    simpa only [Slot.importRequest, List.map_cons, total, importRoute, slot, on, Limbs.read] using
      sent_of_row accepted included pull (show total params r (Slot.importRequest importRoute).count = 1 from on)
  have opens : Entry.Opens log (importRoute.output.read params r) e :=
    Route.opens_of_row accepted included (route := importRoute) on rfl
      (fun reg mem => of_decide_eq_true (List.all_eq_true.mp core reg mem))
      (by intro s h; contradiction) (.of_replay layout_checked replay) compress
  have ok : valid e := (imports.1 _ source).read good opens
  have address : Address.read traces i = e.address :=
    Slot.address_of_slot (bus := 27) batch replay (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      accepted included on slot (List.any_eq_true.mp tied)
  simp only [importPlan, Slot.Interface.Plan.check, Slot.Interface.Plan.typeState, Slot.typeIndex,
    Slot.Interface.Plan.finish, Bool.and_eq_true, List.contains_iff_mem] at plan
  have checks : importPlan.initial ∈ a.interactions ∧ Point.rowStep 95 9 ∈ a.interactions ∧
      Point.rowStep 103 26 ∈ a.interactions ∧
      Address.tied a (.cur 0) (Limbs.row 84).exprs (Limbs.row 50).exprs = true := by
    have facts : importPlan.check a = true := by
      simpa only [importPlan, Slot.Interface.Plan.check, Slot.Interface.Plan.typeState, Slot.typeIndex,
        Slot.Interface.Plan.finish, Bool.and_eq_true, List.contains_iff_mem] using plan
    unfold Slot.Interface.Plan.check at facts
    simp only [Bool.and_eq_true, List.contains_iff_mem] at facts
    exact ⟨facts.1.1.1.1.1.2, by simpa [importPlan, Slot.typeIndex] using facts.1.1.1.1.2,
      facts.1.1.1.2, facts.2⟩
  have first := initial_logged (p := importPlan) (by decide) compress on
    (included _ (L.row_emit accepted checks.1))
  have name := row_logged 95 9 compress on (included _ (L.row_emit accepted checks.2.1))
  have type := row_logged 103 26 compress on (included _ (L.row_emit accepted checks.2.2.1))
  have finishEq : rowDigest r 84 = e.info := by
    have eq := Address.tied_sound (row_total accepted).1
      (show total params r (.cur 0) = 1 from on) checks.2.2.2
    simpa only [e, importRoute, Route.entry, read_row, Limbs.exprs, rowDigest,
      List.map_map, Function.comp_def, total] using eq
  have concat {x y z : Digest} {xs ys : List Digest} (l : Absorb log x xs y)
      (r : Absorb log y ys z) : Absorb log x (xs ++ ys) z := by
    induction l with
    | done => exact r
    | step call _ ih => exact .step call (ih r)
  have body := concat opened (.step link rest)
  rw [← hs, finishEq] at body
  have sizeEq : Swirl.ofNat (earlier ++ digest :: tail).length = cell r.cur 81 := by
    apply Fin.ext
    have eq : (earlier ++ digest :: tail).length = (cell r.cur 81).val := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [eq]
    exact Nat.mod_eq_of_lt (cell r.cur 81).isLt
  refine ⟨e, ok, address.symm, cell r.cur 25,
    [cell r.cur 68,cell r.cur 71,cell r.cur 74,cell r.cur 77,cell r.cur 80,cell r.cur 81],
    rowDigest r 9, rowDigest r 26, earlier ++ digest :: tail, rfl, ?_, ?_, ?_⟩
  · rw [sizeEq]; rfl
  · exact .step first (.step name (.step type body))
  · rw [List.getElem?_append_right (by omega), size, Nat.sub_self]
    rfl

end VLean.K.RecItem
