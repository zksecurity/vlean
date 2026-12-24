import Proof.L.Key
import Proof.L.Reuse
import Proof.J0.Bounds
import Proof.Swirl.Balance

set_option autoImplicit false
namespace VLean.L
open Swirl J0

/-- The inputs and output of a successful table in this circuit evaluation. -/
structure EvaluatedTable (params : Array F) (pvs : List (Array F))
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

theorem evaluate_certificates {params : Array F} {pvs : List (Array F)}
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
  · have hlen : witness.length = 10 := (evaluate_guard h).2.symm
    let t := witness[1]'(by omega)
    have ht : (Generated.circuit.airs.zip witness)[1]? = some (Generated.air1, t) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : 1 < witness.length), t]
      rfl
    obtain ⟨out, hout, hcall⟩ := mapM_mem_in _ _ _ hm _ (List.mem_of_getElem? ht)
    obtain ⟨c, _⟩ := tableCall_certificate hcall (included out hout)
    exact ⟨c⟩

/-- A row of an evaluated table, with all of its events included in the circuit output. -/
structure EvaluatedRow (params : Array F) (events : List Event) (a : Air) where
  frame : Frame
  out : List Event
  success : row a params frame = some out
  included : ∀ e ∈ out, e ∈ events

theorem EvaluatedTable.row_at {params : Array F} {pvs : List (Array F)}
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

private theorem import_header_bit {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event}
    (c : EvaluatedTable params pvs heights events Generated.air42)
    (i : Nat) (hi : i < (c.trace.getD #[]).size) :
    cell (frameAt (c.trace.getD #[]) c.pv i).cur 45 = 0 ∨
      cell (frameAt (c.trace.getD #[]) c.pv i).cur 45 = 1 := by
  obtain ⟨es, _, rows⟩ := (table_facts _ _ _ _ _ _ _ c.success).rows
  cases i with
  | zero =>
    right
    have hz := row_zero (rows 0 hi) (e := .mul .first (.sub (.cur 45) (.lit 1))) (by decide)
    simp only [total, frameAt_first, beq_self_eq_true, ite_true, one_mul] at hz
    grind
  | succ i =>
    left
    have hz := row_zero (rows i (by omega))
      (e := .mul .transition (.next 45)) (by decide)
    have hlast : (frameAt (c.trace.getD #[]) c.pv i).last = false := by
      simp only [frameAt_last, beq_eq_false_iff_ne]
      omega
    simp only [total, hlast, Bool.false_eq_true, ite_false, one_mul] at hz
    rw [show (frameAt (c.trace.getD #[]) c.pv i).next =
      (frameAt (c.trace.getD #[]) c.pv (i + 1)).cur by
        simp only [frameAt, Nat.mod_eq_of_lt hi]] at hz
    exact hz

private theorem signed_receive {out : List Event} {sends receives : List Nat}
    {bus : Nat} {msg : List F} {m : F} (sig : Signed out sends receives)
    (he : ((bus, msg), m) ∈ out) (h0 : m ≠ 0) (h1 : m ≠ 1) :
    m = -1 ∧ bus ∈ receives := by
  rcases sig _ he with hz | ⟨ho, _⟩ | hn
  · exact (h0 hz).elim
  · exact (h1 ho).elim
  · exact hn

private theorem no_claim_send {out : List Event} {sends receives : List Nat}
    {bus : Nat} {msg : List F} {m : F} (sig : Signed out sends receives)
    (he : ((bus, msg), m) ∈ out) (disjoint : ∀ i ∈ sends, i ∉ [15, 36]) :
    bus ∈ [15, 36] → m ≠ 0 → m ≠ -1 → False := by
  intro hb h0 hn
  rcases sig _ he with hz | ⟨_, hs⟩ | ⟨hm, _⟩
  · exact h0 hz
  · exact disjoint bus hs hb
  · exact hn hm

private inductive Provider (s : Setup) (p : Pins) (parent : Roots) (log : Log)
    (heights : List (Option Nat)) (events : List Event) : Nat → List F → Prop where
  | key {bus msg} (allowed : bus ∈ [15, 35, 80, 36])
      (r : EvaluatedRow s.params events Generated.air0)
      (pv : r.frame.pv = p.profile.toArray) (recv : Received r.out bus msg) :
      Provider s p parent log heights events bus msg
  | statement {msg} (r : EvaluatedRow s.params events Generated.air1)
      (recv : Received r.out 15 msg) : Provider s p parent log heights events 15 msg
  | byte {x : F} (valid : x.val < 256) : Provider s p parent log heights events 17 [x, 8]
  | short {x : F} (valid : x.val < 32) : Provider s p parent log heights events 17 [x, 5]
  | power {x : F} (valid : x.val < 32) :
      Provider s p parent log heights events 18 [x, (2 : F) ^ x.val]
  | imports {msg}
      (c : EvaluatedTable s.params (publicValues p parent) heights events Generated.air42)
      (recv : Received c.out 81 msg) : Provider s p parent log heights events 81 msg
  | double {msg} (r : EvaluatedRow s.params events Generated.air46)
      (width : r.frame.cur.size = 76) (recv : Received r.out 84 msg) :
      Provider s p parent log heights events 84 msg
  | path {msg} (r : EvaluatedRow s.params events Generated.air43)
      (width : r.frame.cur.size = 45) (recv : Received r.out 82 msg) :
      Provider s p parent log heights events 82 msg
  | leaf {msg} (r : EvaluatedRow s.params events Generated.air44)
      (recv : Received r.out 83 msg) : Provider s p parent log heights events 83 msg
  | branch {msg} (r : EvaluatedRow s.params events Generated.air45)
      (recv : Received r.out 83 msg) : Provider s p parent log heights events 83 msg
  | hash (c : Call) (inLog : c ∈ log) (left : c.left.length = 8)
      (right : c.right.length = 8) (out : c.out.length = 8) :
      Provider s p parent log heights events 2 (c.left ++ c.right ++ raw c.left c.out)

private theorem classify_local {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {events : List Event} {bus : Nat} {msg : List F} {m : F}
    (hs : checkShape Generated.circuit (publicValues p parent) heights = true)
    {a : Air} (ha : a ∈ Generated.circuit.airs)
    (c : EvaluatedTable s.params (publicValues p parent) heights events a)
    (he : ((bus, msg), m) ∈ c.out) :
    (m ≠ 0 → m ≠ 1 → Provider s p parent log heights events bus msg) ∧
    (bus ∈ [15, 36] → m ≠ 0 → m ≠ -1 → False) := by
  simp only [Generated.circuit, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r, hr, _, hv⟩ := c.event_row he
    have sig := air0_signed r.success
    have hpv : r.frame.pv = p.profile.toArray := hv.trans (Option.some.inj c.pv_eq.symm)
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    exact .key hb r hpv hr
  · obtain ⟨r, hr, _, _⟩ := c.event_row he
    have sig := air1_signed r.success
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .statement r hr
  · have hz := air2_table _ _ _ _ _ _ c.success _ he
    exact ⟨fun h0 _ => (h0 hz).elim, fun _ h0 _ => h0 hz⟩
  · obtain ⟨k, rows, hk, htab⟩ := c.present_of_event he
    have h := air21_table c.shape s.params c.pv k rows c.out (range_height htab (checkShape_height hs hk))
      htab
    obtain ⟨x, hx, hk⟩ := h.2.2.2 _ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    exact ⟨fun _ _ => .byte hx, fun hb _ _ => (by decide : 17 ∉ [15, 36]) hb⟩
  · obtain ⟨k, rows, hk, htab⟩ := c.present_of_event he
    have h := air40_table c.shape s.params c.pv k rows c.out (power_height htab (checkShape_height hs hk))
      htab
    obtain ⟨x, hx, hk | hk⟩ := h.2.2.2 _ he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨fun _ _ => .short hx, fun hb _ _ => (by decide : 17 ∉ [15, 36]) hb⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨fun _ _ => .power hx, fun hb _ _ => (by decide : 18 ∉ [15, 36]) hb⟩
  · obtain ⟨es, hes, hr⟩ := (table_facts _ _ _ _ _ _ _ c.success).rows
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp (hes ▸ he)
    have hi := List.mem_range.mp hi
    have sig := air42_signed (hr i hi) (import_header_bit c i hi)
    refine ⟨?_, no_claim_send sig hm (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hm h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .imports c he
  · obtain ⟨r, hr, hw, _⟩ := c.event_row he
    have sig := path_signed r.success
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .path r hw hr
  · obtain ⟨r, hr, _, _⟩ := c.event_row he
    have sig := air44_signed r.success
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .leaf r hr
  · obtain ⟨r, hr, _, _⟩ := c.event_row he
    have sig := air45_signed r.success
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .branch r hr
  · obtain ⟨r, hr, hw, _⟩ := c.event_row he
    have sig := air46_signed r.success
    refine ⟨?_, no_claim_send sig hr (by decide)⟩
    intro h0 h1
    obtain ⟨rfl, hb⟩ := signed_receive sig hr h0 h1
    obtain rfl := List.mem_singleton.mp hb
    exact .double r hw hr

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
    {heights : List (Option Nat)} {events : List Event} {msg : List F} (src : Provider s p parent log heights events 17 msg) :
    ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32) := by
  cases src with
  | key allowed => exact ((by decide : 17 ∉ [15, 35, 80, 36]) allowed).elim
  | byte valid => exact ⟨_, .inl ⟨rfl, valid⟩⟩
  | short valid => exact ⟨_, .inr ⟨rfl, valid⟩⟩

private theorem Provider.logged {s : Setup} {p : Pins} {parent : Roots} {log : Log}
    {heights : List (Option Nat)} {events : List Event} {msg : List F} (src : Provider s p parent log heights events 2 msg) :
    ∃ c ∈ log, c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
      msg = c.left ++ c.right ++ raw c.left c.out := by
  cases src with
  | key allowed => exact ((by decide : 2 ∉ [15, 35, 80, 36]) allowed).elim
  | hash c h hc₁ hc₂ hc₃ => exact ⟨c, h, hc₁, hc₂, hc₃, rfl⟩

private theorem child_signed {imports exports preHash : Vector F 8} {e : Event}
    (h : e ∈ childEvents imports exports preHash) :
    e.2 = 1 ∧ e.1.1 ∈ [15, 36] := by
  simp only [childEvents, List.mem_append, List.mem_singleton] at h
  rcases h with (h | h) | rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, by simp⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, by simp⟩
  · exact ⟨rfl, by simp⟩

private theorem event_bound {s : Setup} {p : Pins} {out : Roots}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock events : List Event}
    {imports exports preHash : Vector F 8}
    (limit : stock.length ≤ Generated.recursiveCircuit.stockLimit)
    (ev : evaluate Generated.circuit s.params (publicValues p out) heights witness =
      some events) :
    (events ++ (childEvents imports exports preHash ++ stock)).length < 2013265921 := by
  have h := evaluate_length _ _ _ _ _ _ ev
  have concrete :
      (Generated.circuit.airs.map (·.interactions.length)).sum * 2 ^ Generated.circuit.maxLog +
      17 + Generated.recursiveCircuit.stockLimit < 2013265921 := by decide +kernel
  simp only [List.length_append, childEvents_length]
  omega

/-- All the local rows and lookup providers needed by the Link rule. -/
structure Routed (s : Setup) (p : Pins) (parent : Roots) (log : Log) (heights : List (Option Nat))
    (imports exports preHash : Vector F 8) (events es : List Event) : Prop where
  bytes : ByteOK es
  hashes : HashOK log es
  powers : ∀ msg, Sent es 18 msg → ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32
  paths : PathOK log es
  doubles : DoubleOK log es
  importTable : ∀ msg, Sent es 81 msg →
    ∃ c : EvaluatedTable s.params (publicValues p parent) heights events Generated.air42,
      Received c.out 81 msg
  treeRow : ∀ msg, Sent es 83 msg →
    (∃ r : EvaluatedRow s.params events Generated.air44, Received r.out 83 msg) ∨
    (∃ r : EvaluatedRow s.params events Generated.air45, Received r.out 83 msg)
  key : Sent es 80 [0, 0, 0] → preHash = p.kernelPre
  read : ∀ msg, Received es 15 msg → Sent (childEvents imports exports preHash) 15 msg
  statement : ∃ r : EvaluatedRow s.params events Generated.air1,
    r.frame.first = true ∧ r.frame.pv = parent.values.toArray
  local_included : ∀ e ∈ events, e ∈ es
  heightShape : checkShape Generated.circuit (publicValues p parent) heights = true
  verifierHashes : ∀ msg, Sent es 2 msg → ∃ c ∈ log,
    c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
    msg = c.left ++ c.right ++ raw c.left c.out
  verifierRanges : ∀ msg, Sent es 17 msg →
    ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32)

theorem routing {s : Setup} {log : Log} {p : Pins} {out : Roots}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock : List Event}
    {imports exports preHash : Vector F 8} (setup : s.Logged log)
    (h : Accepted s log p imports exports preHash out heights witness stock) :
    ∃ events, Routed s p out log heights imports exports preHash events
      (events ++ (childEvents imports exports preHash ++ stock)) := by
  obtain ⟨size, _, limit, stockOK, events, ev, balance⟩ := h
  let child := childEvents imports exports preHash
  let es := events ++ (child ++ stock)
  have shape := (evaluate_guard ev).1
  have small : es.length < 2013265921 := event_bound limit ev
  obtain ⟨certify, ⟨statement⟩⟩ := evaluate_certificates ev
  have sub : ∀ e ∈ events, e ∈ es := fun _ h => List.mem_append_left _ h
  have forward (bus : Nat) (msg : List F) (sent : Sent es bus msg) :
      Provider s p out log heights events bus msg := by
    obtain ⟨m, hm, h0, h1⟩ := balance.match_send small sent
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨air, hair, ct, ht⟩ := certify _ hm
      exact (classify_local shape hair ct ht).1 h0 h1
    rcases List.mem_append.mp hm with hm | hm
    · exact (h1 (child_signed hm).1).elim
    · rcases stockOK _ hm with ⟨hm, _⟩ | ⟨c, hc, hl, hr, ho, hk⟩
      · exact (h1 hm).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact .hash c hc hl hr ho
  have matchRead (bus : Nat) (hbus : bus ∈ [15, 36]) (msg : List F)
      (recv : Received es bus msg) : Sent child bus msg := by
    obtain ⟨m, hm, h0, hn⟩ := balance.match_receive small recv
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨air, hair, ct, ht⟩ := certify _ hm
      exact ((classify_local (log := log) shape hair ct ht).2 hbus h0 hn).elim
    rcases List.mem_append.mp hm with hm | hm
    · have h1 := (child_signed hm).1
      change m = 1 at h1
      rwa [h1] at hm
    · rcases stockOK _ hm with ⟨_, hk⟩ | ⟨c, _, _, _, _, hk⟩
      · change bus ∈ [17, 18, 2] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus hk
        omega
      · have : bus = 2 := congrArg Prod.fst hk
        subst bus
        exact ((by decide : 2 ∉ [15, 36]) hbus).elim
  have bytes : ByteOK es := by
    intro x sent
    obtain ⟨y, ⟨he, hy⟩ | ⟨he, _⟩⟩ := (forward 17 [x, 8] sent).range
    · obtain rfl := (List.cons.inj he).1
      exact hy
    · exact ((by decide : (8 : F) ≠ 5) (List.cons.inj (List.cons.inj he).2).1).elim
  have hashes : HashOK log es := by
    intro x y z hx hy hz sent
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
  refine ⟨events, bytes, hashes, ?_, ?_, ?_, ?_, ?_, ?_,
    matchRead 15 (by decide), ?_, sub, shape, ?_, ?_⟩
  · intro msg sent
    cases forward 18 msg sent with
    | key allowed => exact ((by decide : 18 ∉ [15, 35, 80, 36]) allowed).elim
    | power valid => exact ⟨_, rfl, valid⟩
  · apply path_sound size.1 setup.1 bytes hashes
    intro msg sent
    cases forward 82 msg sent with
    | key allowed => exact ((by decide : 82 ∉ [15, 35, 80, 36]) allowed).elim
    | path r hw hr => exact ⟨r.frame, r.out, hw, path_row size r.success, hr,
        fun e he => sub e (r.included e he)⟩
  · apply double_sound size.1 setup.1 bytes hashes
    intro msg sent
    cases forward 84 msg sent with
    | key allowed => exact ((by decide : 84 ∉ [15, 35, 80, 36]) allowed).elim
    | double r hw hr => exact ⟨r.frame, r.out, hw, double_row size r.success, hr,
        fun e he => sub e (r.included e he)⟩
  · intro msg sent
    cases forward 81 msg sent with
    | key allowed => exact ((by decide : 81 ∉ [15, 35, 80, 36]) allowed).elim
    | imports c hr => exact ⟨c, hr⟩
  · intro msg sent
    cases forward 83 msg sent with
    | key allowed => exact ((by decide : 83 ∉ [15, 35, 80, 36]) allowed).elim
    | leaf r hr => exact .inl ⟨r, hr⟩
    | branch r hr => exact .inr ⟨r, hr⟩
  · intro sent
    cases forward 80 _ sent with
    | key _ r pv recv =>
      have read := air0_consistency_preHash r.success pv recv
      have matched := matchRead 36 (by decide) _ (sub _ (r.included _ read))
      simp only [Sent, child, childEvents, List.mem_append, List.mem_singleton] at matched
      rcases matched with (hm | hm) | hm
      · obtain ⟨_, _, hm⟩ := List.mem_map.mp hm
        have : (15 : Nat) = 36 := congrArg (fun e : Event => e.1.1) hm
        omega
      · obtain ⟨_, _, hm⟩ := List.mem_map.mp hm
        have : (15 : Nat) = 36 := congrArg (fun e : Event => e.1.1) hm
        omega
      · have he := List.cons.inj (congrArg (fun e : Event => e.1.2) hm)
        exact Vector.toList_inj.mp he.2.symm
  · have req : statement.shape.required = true := by
      have eq : statement.shape = ⟨true, 56, [], 16, true⟩ :=
        Option.some.inj statement.shape_eq.symm
      rw [eq]
    obtain ⟨rows, hrows, _⟩ := statement.row_at
    have zero := statement.nonempty req
    obtain ⟨_, pv, first⟩ := hrows 0 zero
    exact ⟨rows 0 zero, first, pv.trans (Option.some.inj statement.pv_eq.symm)⟩
  · intro msg h
    exact (forward 2 msg h).logged
  · intro msg h
    exact (forward 17 msg h).range

#print axioms routing

end VLean.L
