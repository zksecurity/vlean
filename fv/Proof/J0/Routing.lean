import Proof.J0.Bounds
import Proof.J0.Claims
import Proof.J0.Double
import Proof.J0.Item
import Proof.J0.Key
import Proof.J0.Path
import Proof.J0.Range
import Proof.J0.Statement
import Proof.Swirl.Balance

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-- The inputs and output of a successful table in this circuit evaluation. -/
private structure EvaluatedTable (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (events : List Event) (a : Air) where
  shape : AirShape
  pv : Array F
  height : Option Nat
  trace : Option Trace
  out : List Event
  shape_eq : Generated.circuit.shapes[a.id]? = some shape
  pv_eq : pvs[a.id]? = some pv
  height_eq : heights[a.id]? = some height
  success : table a shape params pv height trace = some out
  included : ∀ e ∈ out, e ∈ events

private theorem tableCall_certificate {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events out : List Event} {a : Air} {t : Option Trace}
    (h : tableCall Generated.circuit params pvs heights (a, t) = some out)
    (sub : ∀ e ∈ out, e ∈ events) :
    ∃ c : EvaluatedTable params pvs heights events a, c.out = out := by
  simp only [tableCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨shape, hs, pv, hp, height, hh, ht⟩ := h
  exact ⟨⟨shape, pv, height, t, out, hs, hp, hh, ht, sub⟩, rfl⟩

private theorem evaluate_certificates {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {events : List Event}
    (h : evaluate Generated.circuit params pvs heights witness = some events) :
    (∀ e ∈ events, ∃ a ∈ Generated.circuit.airs,
      ∃ c : EvaluatedTable params pvs heights events a, e ∈ c.out) ∧
    Nonempty (EvaluatedTable params pvs heights events Generated.air1) := by
  obtain ⟨outputs, hm, hf⟩ := evaluate_tables _ _ _ _ _ _ h
  have included : ∀ out ∈ outputs, ∀ e ∈ out, e ∈ events := by
    intro out hout e he
    rw [← hf]
    exact List.mem_flatten.mpr ⟨out, hout, he⟩
  constructor
  · intro e he
    rw [← hf, List.mem_flatten] at he
    obtain ⟨out, hout, he⟩ := he
    obtain ⟨⟨a, t⟩, hat, hcall⟩ := mapM_mem_out _ _ _ hm out hout
    obtain ⟨c, rfl⟩ := tableCall_certificate hcall (included out hout)
    exact ⟨a, (List.of_mem_zip hat).1, c, he⟩
  · have hlen : witness.length = 8 := (evaluate_guard h).2.symm
    let t := witness[1]'(by omega)
    have ht : (Generated.circuit.airs.zip witness)[1]? = some (Generated.air1, t) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : 1 < witness.length), t]
      rfl
    obtain ⟨out, hout, hcall⟩ := mapM_mem_in _ _ _ hm _ (List.mem_of_getElem? ht)
    obtain ⟨c, _⟩ := tableCall_certificate hcall (included out hout)
    exact ⟨c⟩

/-- A row of an evaluated table, with all of its events included in the circuit output. -/
private structure EvaluatedRow (params : Array F) (events : List Event) (a : Air) where
  frame : Frame
  out : List Event
  success : row a params frame = some out
  included : ∀ e ∈ out, e ∈ events

private theorem EvaluatedTable.row_at {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) :
    ∃ rows : (i : Nat) → i < (c.trace.getD #[]).size → EvaluatedRow params events a,
      (∀ i hi, (rows i hi).frame.cur.size = c.shape.commonWidth ∧
        (rows i hi).frame.pv = c.pv ∧ (rows i hi).frame.first = (i == 0)) ∧
      (∀ e ∈ c.out, ∃ i hi, e ∈ (rows i hi).out) := by
  have hf := table_facts _ _ _ _ _ _ _ c.success
  obtain ⟨evs, hev, hrow⟩ := hf.rows
  have sub (i : Nat) (hi : i < (c.trace.getD #[]).size) : ∀ e ∈ evs i, e ∈ events := by
    intro e he
    apply c.included
    rw [hev, List.mem_flatMap]
    exact ⟨i, List.mem_range.mpr hi, he⟩
  refine ⟨fun i hi => ⟨frameAt (c.trace.getD #[]) c.pv i, evs i, hrow i hi, sub i hi⟩, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, rfl, rfl⟩
    rw [frameAt_cur _ _ _ hi]
    exact hf.width _ (Array.getElem_mem hi)
  · intro e he
    rw [hev, List.mem_flatMap] at he
    obtain ⟨i, hi, he⟩ := he
    exact ⟨i, List.mem_range.mp hi, he⟩

private theorem EvaluatedTable.nonempty {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) (required : c.shape.required = true) :
    0 < (c.trace.getD #[]).size := by
  have hf := table_facts _ _ _ _ _ _ _ c.success
  obtain ⟨k, hk⟩ := hf.height_of_required required
  obtain ⟨rows, ht, hsz, _⟩ := hf.present k hk
  rw [ht, Option.getD_some, hsz]
  exact Nat.two_pow_pos k

private theorem EvaluatedTable.present_of_event {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) {e : Event} (he : e ∈ c.out) :
    ∃ k rows, heights[a.id]? = some (some k) ∧
      table a c.shape params c.pv (some k) (some rows) = some c.out := by
  have hf := table_facts _ _ _ _ _ _ _ c.success
  cases hh : c.height with
  | none => simp [(hf.absent hh).2.2.2] at he
  | some k =>
    obtain ⟨rows, ht, _⟩ := hf.present k hh
    exact ⟨k, rows, c.height_eq.trans (congrArg some hh), hh ▸ ht ▸ c.success⟩

private theorem EvaluatedTable.event_row {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) {e : Event} (he : e ∈ c.out) :
    ∃ r : EvaluatedRow params events a, e ∈ r.out ∧
      r.frame.cur.size = ((Generated.circuit.shapes[a.id]?).map AirShape.commonWidth).getD 0 ∧
      r.frame.pv = c.pv := by
  obtain ⟨rows, hrows, hmem⟩ := c.row_at
  obtain ⟨i, hi, he⟩ := hmem e he
  obtain ⟨hw, hp, _⟩ := hrows i hi
  exact ⟨rows i hi, he, by simpa only [c.shape_eq, Option.map_some, Option.getD_some] using hw, hp⟩

/-- The modeled providers of the buses that take requests in this proof. -/
private inductive Provider (s : Setup) (p : Pins) (parent : Roots) (log : Log)
    (events : List Event) : Nat → List F → Prop where
  | key {bus msg} (allowed : bus ∈ [15, 35, 36, 80])
      (r : EvaluatedRow s.params events Generated.air0)
      (pv : r.frame.pv = p.profile.toArray) (recv : Received r.out bus msg) :
      Provider s p parent log events bus msg
  | statement {msg} (r : EvaluatedRow s.params events Generated.air1)
      (pv : r.frame.pv = parent.values.toArray) (recv : Received r.out 15 msg) :
      Provider s p parent log events 15 msg
  | byte {x : F} (valid : x.val < 256) : Provider s p parent log events 17 [x, 8]
  | short {x : F} (valid : x.val < 32) : Provider s p parent log events 17 [x, 5]
  | power {x : F} (valid : x.val < 32) : Provider s p parent log events 18 [x, (2 : F) ^ x.val]
  | double {msg} (r : EvaluatedRow s.params events Generated.air42)
      (width : r.frame.cur.size = 76) (recv : Received r.out 84 msg) :
      Provider s p parent log events 84 msg
  | path {msg} (r : EvaluatedRow s.params events Generated.air43)
      (width : r.frame.cur.size = 45) (recv : Received r.out 82 msg) :
      Provider s p parent log events 82 msg
  | item {msg} (r : EvaluatedRow s.params events Generated.air44)
      (width : r.frame.cur.size = 51) (recv : Received r.out 85 msg) :
      Provider s p parent log events 85 msg
  | hash (c : Call) (inLog : c ∈ log) (left : c.left.length = 8)
      (right : c.right.length = 8) (out : c.out.length = 8) :
      Provider s p parent log events 2 (c.left ++ c.right ++ raw c.left c.out)

private theorem signed_receive {out : List Event} {sends receives : List Nat}
    {bus : Nat} {msg : List F} {m : F} (sig : Signed out sends receives)
    (he : ((bus, msg), m) ∈ out) (h0 : m ≠ 0) (h1 : m ≠ 1) :
    m = -1 ∧ bus ∈ receives := by
  rcases sig _ he with hz | ⟨ho, _⟩ | hn
  · exact (h0 hz).elim
  · exact (h1 ho).elim
  · exact hn

private theorem signed_send {out : List Event} {sends receives : List Nat}
    {bus : Nat} {msg : List F} {m : F} (sig : Signed out sends receives)
    (he : ((bus, msg), m) ∈ out) (h0 : m ≠ 0) (hn : m ≠ -1) :
    m = 1 ∧ bus ∈ sends := by
  rcases sig _ he with hz | hp | ⟨hm, _⟩
  · exact (h0 hz).elim
  · exact hp
  · exact (hn hm).elim

private theorem signed_no_claim_send {out : List Event} {sends receives : List Nat}
    {bus : Nat} {msg : List F} {m : F} (sig : Signed out sends receives)
    (he : ((bus, msg), m) ∈ out) (disjoint : ∀ i ∈ sends, i ∉ [15, 36]) :
    bus ∈ [15, 36] → m ≠ 0 → m ≠ -1 → False := by
  intro hb h0 hn
  exact disjoint bus (signed_send sig he h0 hn).2 hb

/-- Local events of a receiver's polarity have a modeled provider. Local events of a
sender's polarity cannot supply child public values or child pre-hashes. -/
private theorem classify_local {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {events : List Event} {bus : Nat} {msg : List F} {m : F}
    (hs : checkShape Generated.circuit (publicValues p parent) heights = true)
    {a : Air} (ha : a ∈ Generated.circuit.airs)
    (c : EvaluatedTable s.params (publicValues p parent) heights events a)
    (he : ((bus, msg), m) ∈ c.out) :
    (m ≠ 0 → m ≠ 1 → Provider s p parent log events bus msg) ∧
    (bus ∈ [15, 36] → m ≠ 0 → m ≠ -1 → False) := by
  simp only [Generated.circuit, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r, hr, _, hv⟩ := c.event_row he
    have sig := key_signed r.success
    have hpv : r.frame.pv = p.profile.toArray := hv.trans (Option.some.inj c.pv_eq.symm)
    refine ⟨?_, signed_no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    exact .key hb r hpv hr
  · obtain ⟨r, hr, _, hv⟩ := c.event_row he
    have sig := statement_signed r.success
    have hpv : r.frame.pv = parent.values.toArray := hv.trans (Option.some.inj c.pv_eq.symm)
    refine ⟨?_, signed_no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .statement r hpv hr
  · have hz := air2_table _ _ _ _ _ _ c.success _ he
    exact ⟨fun h0 _ => (h0 hz).elim, fun _ h0 _ => h0 hz⟩
  · obtain ⟨k, rows, hk, htab⟩ := c.present_of_event he
    have h := air21_table c.shape s.params c.pv k rows c.out (checkShape_height hs hk) htab
    obtain ⟨x, hx, hk⟩ := h.2.2.2 _ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    exact ⟨fun _ _ => .byte hx, fun hb _ _ => (by decide : 17 ∉ [15, 36]) hb⟩
  · obtain ⟨k, rows, hk, htab⟩ := c.present_of_event he
    have h := air40_table c.shape s.params c.pv k rows c.out (checkShape_height hs hk) htab
    obtain ⟨x, hx, hk | hk⟩ := h.2.2.2 _ he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨fun _ _ => .short hx, fun hb _ _ => (by decide : 17 ∉ [15, 36]) hb⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨fun _ _ => .power hx, fun hb _ _ => (by decide : 18 ∉ [15, 36]) hb⟩
  · obtain ⟨r, hr, hw, _⟩ := c.event_row he
    have sig := double_signed r.success
    refine ⟨?_, signed_no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .double r hw hr
  · obtain ⟨r, hr, hw, _⟩ := c.event_row he
    have sig := path_signed r.success
    refine ⟨?_, signed_no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .path r hw hr
  · obtain ⟨r, hr, hw, _⟩ := c.event_row he
    have sig := item_signed r.success
    refine ⟨?_, signed_no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .item r hw hr

private theorem raw_injective {x z z' : Digest} (hz : z.length = x.length)
    (hz' : z'.length = x.length) (h : raw x z = raw x z') : z = z' := by
  induction x generalizing z z' with
  | nil => simp at hz hz'; simp [hz, hz']
  | cons a xs ih =>
    cases z with
    | nil => simp at hz
    | cons b bs =>
      cases z' with
      | nil => simp at hz'
      | cons c cs =>
        simp only [raw, List.zipWith_cons_cons] at h
        obtain ⟨hb, ht⟩ := List.cons.inj h
        have hv := congrArg Fin.val hb
        simp only [Fin.val_sub] at hv
        have := a.isLt
        have := b.isLt
        have := c.isLt
        have hbc : b = c := Fin.ext (by omega)
        rw [hbc, ih (Nat.succ.inj hz) (Nat.succ.inj hz') ht]

private theorem Provider.range {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {events : List Event} {msg : List F} (src : Provider s p parent log events 17 msg) :
    ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32) := by
  cases src with
  | key allowed => exact ((by decide : 17 ∉ [15, 35, 36, 80]) allowed).elim
  | byte valid => exact ⟨_, .inl ⟨rfl, valid⟩⟩
  | short valid => exact ⟨_, .inr ⟨rfl, valid⟩⟩

private theorem Provider.logged {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {events : List Event} {msg : List F} (src : Provider s p parent log events 2 msg) :
    ∃ c ∈ log, c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
      msg = c.left ++ c.right ++ raw c.left c.out := by
  cases src with
  | key allowed => exact ((by decide : 2 ∉ [15, 35, 36, 80]) allowed).elim
  | hash c h hc₁ hc₂ hc₃ => exact ⟨c, h, hc₁, hc₂, hc₃, rfl⟩

/-- All public-value interactions of the modeled AIRs are reads, even before
using bus balance or any assumption about the omitted verifier. -/
theorem local_pv_reads {s : Setup} {p : Pins} {out : Roots} {heights : List (Option Nat)}
    {witness : List (Option Trace)} (events : List Event)
    (ev : evaluate Generated.circuit s.params (publicValues p out) heights witness = some events) :
    ∀ e ∈ events, e.1.1 = 15 → e.2 = 0 ∨ e.2 = -1 := by
  rintro ⟨⟨bus, msg⟩, m⟩ he hbus
  change bus = 15 at hbus
  subst bus
  obtain ⟨air, hair, ct, ht⟩ := (evaluate_certificates ev).1 _ he
  have polar := (classify_local (log := []) (evaluate_guard ev).1 hair ct ht).2 (by decide)
  by_cases hn : m = 0
  · exact .inl hn
  · exact .inr (Classical.byContradiction (polar hn))

/-- Resolve all verifier lookups before assuming anything about child claims,
public-value reads or the events on any other bus. -/
theorem shared_lookups (s : Setup) (log : Log) (p : Pins) (out : Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace)) (boundary : List Event)
    (limit : boundary.length ≤ 1024 * 2^19)
    (shared : ∀ e ∈ boundary, e.1.1 ∈ [2, 17, 18] → StockEvent log e)
    (sat : Sat Generated.circuit s.params (publicValues p out) heights witness boundary) :
    (∀ msg, ((2, msg), 1) ∈ boundary → ∃ c ∈ log,
      c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
      msg = c.left ++ c.right ++ List.zipWith (· - ·) c.out c.left) ∧
    (∀ msg, ((17, msg), 1) ∈ boundary →
      ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32)) ∧
    (∀ msg, ((18, msg), 1) ∈ boundary →
      ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32) := by
  obtain ⟨localEvents, ev, balance⟩ := sat
  have hs := (evaluate_guard ev).1
  have small : (localEvents ++ boundary).length < 2013265921 := by
    have h1 := evaluate_length Generated.circuit s.params (publicValues p out) heights witness
      localEvents ev
    have hmax : Generated.circuit.maxLog = 19 := rfl
    have hsum : (Generated.circuit.airs.map (·.interactions.length)).sum = 137 := by decide
    rw [hmax, hsum] at h1
    simp only [List.length_append]
    omega
  obtain ⟨certify, _⟩ := evaluate_certificates ev
  have forward (bus : Nat) (hbus : bus ∈ [2, 17, 18]) (msg : List F)
      (sent : ((bus, msg), 1) ∈ boundary) :
      Provider s p out log localEvents bus msg := by
    obtain ⟨m, hm, h0, h1⟩ := balance.match_send small (List.mem_append_right _ sent)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨air, hair, ct, ht⟩ := certify _ hm
      exact (classify_local hs hair ct ht).1 h0 h1
    · rcases shared _ hm hbus with ⟨hm1, _⟩ | ⟨c, hc, hl, hr, ho, hk⟩
      · exact (h1 hm1).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact .hash c hc hl hr ho
  refine ⟨?_, ?_, ?_⟩
  · intro msg sent
    exact (forward 2 (by decide) msg sent).logged
  · intro msg sent
    exact (forward 17 (by decide) msg sent).range
  · intro msg sent
    cases forward 18 (by decide) msg sent with
    | key allowed => exact ((by decide : 18 ∉ [15, 35, 36, 80]) allowed).elim
    | power valid => exact ⟨_, rfl, valid⟩

/-- Route requests in an accepted J0 slice to the exported tables and the recursive
verifier's boundary events. The row sign certificates apply to the generated AIRs. -/
theorem routing {s : Setup} {log : Log} {p : Pins} {a : Child} {b : Option Child} {parent : Roots}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock : List Event}
    (h : Accepted s log p a b parent heights witness stock) :
    ∃ es : List Event,
      (∀ msg, Sent stock 2 msg → ∃ c ∈ log,
        c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
        msg = c.left ++ c.right ++ raw c.left c.out) ∧
      (∀ msg, Sent stock 17 msg →
        ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32)) ∧
      (∀ msg, Sent stock 18 msg → ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32) ∧
      ByteOK es ∧ HashOK log es ∧ Source Generated.air42 76 84 s es ∧
      Source Generated.air43 45 82 s es ∧ Source Generated.air44 51 85 s es ∧
      (∀ c ∈ a :: b.toList, ∃ (slot : F) (r : Frame) (out : List Event),
        r.pv = p.profile.toArray ∧ KeyReads es slot c ∧ row Generated.air0 s.params r = some out ∧
        Received out 35 ([slot, 3, 0, 0] ++ c.cache) ∧ (∀ e ∈ out, e ∈ es)) ∧
      (∃ (r : Frame) (out : List Event), r.pv = parent.values.toArray ∧
        RootReads es a b ∧ row Generated.air1 s.params r = some out ∧
        (∀ e ∈ out, e ∈ es) ∧ ((b = none ∧ r.first = true) ∨ ∃ v, Received out 15 [1, 1, 0, v])) := by
  obtain ⟨_, _, ha, hb, _, hstockLen, hstock, localEvents, ev, balance⟩ := h
  let es := localEvents ++ (childEvents a b ++ stock)
  have hs := (evaluate_guard ev).1
  have small : es.length < 2013265921 := event_bound ha hb hstockLen ev
  obtain ⟨certify, ⟨statement⟩⟩ := evaluate_certificates ev
  have includeLocal {e : Event} (he : e ∈ localEvents) : e ∈ es := List.mem_append_left _ he
  have includeChild {e : Event} (he : e ∈ childEvents a b) : e ∈ es :=
    List.mem_append_right _ (List.mem_append_left _ he)
  have includeStock {e : Event} (he : e ∈ stock) : e ∈ es :=
    List.mem_append_right _ (List.mem_append_right _ he)
  have forward (bus : Nat) (msg : List F) (sent : Sent es bus msg) :
      Provider s p parent log localEvents bus msg := by
    obtain ⟨m, hm, h0, h1⟩ := balance.match_send small sent
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨air, hair, ct, ht⟩ := certify _ hm
      exact (classify_local hs hair ct ht).1 h0 h1
    rcases List.mem_append.mp hm with hm | hm
    · exact (List.not_mem_nil ((signed_receive (child_signed a b) hm h0 h1).2)).elim
    · rcases hstock _ hm with ⟨hm, _⟩ | ⟨c, hc, hl, hr, ho, hk⟩
      · exact (h1 hm).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact .hash c hc hl hr ho
  have matchRead (bus : Nat) (hbus : bus ∈ [15, 36]) (msg : List F)
      (recv : Received es bus msg) : Sent (childEvents a b) bus msg := by
    obtain ⟨m, hm, h0, hn⟩ := balance.match_receive small recv
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨air, hair, ct, ht⟩ := certify _ hm
      exact ((classify_local (log := log) hs hair ct ht).2 hbus h0 hn).elim
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨rfl, _⟩ := signed_send (child_signed a b) hm h0 hn
      exact hm
    · rcases hstock _ hm with ⟨_, hk⟩ | ⟨c, _, _, _, _, hk⟩
      · change bus ∈ [17, 18, 2] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus hk
        omega
      · have : bus = 2 := congrArg Prod.fst hk
        subst bus
        exact ((by decide : 2 ∉ [15, 36]) hbus).elim
  obtain ⟨rootReads, keyA, keyB⟩ := child_reads ha hb matchRead
  have keyWitness (slot : F) (c : Child) (reads : KeyReads es slot c)
      (cache : Sent (childEvents a b) 35 ([slot, 3, 0, 0] ++ c.cache)) :
      ∃ (r : Frame) (out : List Event), r.pv = p.profile.toArray ∧ KeyReads es slot c ∧
        row Generated.air0 s.params r = some out ∧ Received out 35 ([slot, 3, 0, 0] ++ c.cache) ∧
        (∀ e ∈ out, e ∈ es) := by
    cases forward 35 _ (includeChild cache) with
    | key _ r hpv hr =>
      exact ⟨r.frame, r.out, hpv, reads, r.success, hr, fun e he => includeLocal (r.included e he)⟩
  refine ⟨es, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro msg sent
    exact (forward 2 msg (includeStock sent)).logged
  · intro msg sent
    exact (forward 17 msg (includeStock sent)).range
  · intro msg sent
    cases forward 18 msg (includeStock sent) with
    | key allowed => exact ((by decide : 18 ∉ [15, 35, 36, 80]) allowed).elim
    | power valid => exact ⟨_, rfl, valid⟩
  · intro x sent
    obtain ⟨y, ⟨he, hy⟩ | ⟨he, _⟩⟩ := (forward 17 [x, 8] sent).range
    · obtain rfl := (List.cons.inj he).1
      exact hy
    · exact ((by decide : (8 : F) ≠ 5) (List.cons.inj (List.cons.inj he).2).1).elim
  · intro x y z hx hy hz sent
    obtain ⟨⟨l, r, o⟩, hc, hl, hr, ho, he⟩ := (forward 2 _ sent).logged
    change l.length = 8 at hl
    change r.length = 8 at hr
    change o.length = 8 at ho
    change x ++ y ++ raw x z = l ++ r ++ raw l o at he
    simp only [List.append_assoc] at he
    obtain ⟨hx', htail⟩ := List.append_inj he (hx.trans hl.symm)
    obtain ⟨hy', hraw⟩ := List.append_inj htail (hy.trans hr.symm)
    subst l
    subst r
    have hz' := raw_injective (hz.trans hx.symm) (ho.trans hx.symm) hraw
    subst o
    exact hc
  · intro msg sent
    cases forward 84 msg sent with
    | key allowed => exact ((by decide : 84 ∉ [15, 35, 36, 80]) allowed).elim
    | double r hw hr => exact ⟨r.frame, r.out, hw, r.success, hr, fun e he => includeLocal (r.included e he)⟩
  · intro msg sent
    cases forward 82 msg sent with
    | key allowed => exact ((by decide : 82 ∉ [15, 35, 36, 80]) allowed).elim
    | path r hw hr => exact ⟨r.frame, r.out, hw, r.success, hr, fun e he => includeLocal (r.included e he)⟩
  · intro msg sent
    cases forward 85 msg sent with
    | key allowed => exact ((by decide : 85 ∉ [15, 35, 36, 80]) allowed).elim
    | item r hw hr => exact ⟨r.frame, r.out, hw, r.success, hr, fun e he => includeLocal (r.included e he)⟩
  · intro c hc
    obtain ⟨cacheA, cacheB⟩ := child_cache a b
    rcases List.mem_cons.mp hc with hca | hc
    · subst c
      exact ⟨0, keyWitness 0 a keyA cacheA⟩
    · have hcb : c ∈ b := Option.mem_def.mpr (Option.mem_toList.mp hc)
      exact ⟨1, keyWitness 1 c (keyB c hcb) (cacheB c hcb)⟩
  · cases b with
    | none =>
      have req : statement.shape.required = true := by
        have hshape : statement.shape = ⟨true, 39, [], 16, true⟩ := Option.some.inj statement.shape_eq.symm
        rw [hshape]
      obtain ⟨rows, hrows, _⟩ := statement.row_at
      have hzero := statement.nonempty req
      let r := rows 0 hzero
      obtain ⟨_, hpv, hfirst⟩ := hrows 0 hzero
      have hpv : r.frame.pv = parent.values.toArray := hpv.trans (Option.some.inj statement.pv_eq.symm)
      exact ⟨r.frame, r.out, hpv, rootReads, r.success, fun e he => includeLocal (r.included e he),
        .inl ⟨rfl, hfirst⟩⟩
    | some c =>
      obtain ⟨v, hv⟩ := child_second a c (hb c (by simp))
      cases forward 15 _ (includeChild hv) with
      | key _ r _ recv => exact (key_no_roots r.success recv).elim
      | statement r hpv recv =>
        exact ⟨r.frame, r.out, hpv, rootReads, r.success, fun e he => includeLocal (r.included e he),
          .inr ⟨v, recv⟩⟩

end VLean.J0
