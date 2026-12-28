import Proof.K.Exports.Rows
import Proof.L.Batch
import Proof.Swirl.Balance

/-! An authenticated opening at the K exports public value reaches a unit
request on ExportCore or JudgmentExport. The inventory and height checks
link the proof to the candidate key. The only other local semantics supplied
by the adapter are the logged compression calls and the authentication of
cores requested by export leaves. -/

set_option autoImplicit false
namespace VLean.K.Exports

open Swirl J0

/-- The modeled K events balance on the internal ExportTree bus. -/
def TreeBalanced (events : List Event) : Prop :=
  ∀ msg : List F, net events (44, msg) = 0

/-- Every export leaf request refers to a core authenticated with the CORE tag. -/
def CoreRequestsLogged (events : List Event) (log : Log) : Prop :=
  ∀ core : Digest, CoreRequested events core →
    ∃ address info axiomSet : Digest, Hash log 81 [address, info, axiomSet] core

private theorem net_of_no_key {events : List Event} {key : Key}
    (absent : ∀ e ∈ events, e.1 ≠ key) : net events key = 0 := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    rw [net_cons, ite_eq_right (absent e List.mem_cons_self),
      ih (fun e he => absent e (List.mem_cons_of_mem _ he))]
    rfl

/-- Balance of the whole event list implies balance of the local export-tree
bus whenever the abstracted boundary contributes no events on that bus. -/
theorem treeBalanced_of_boundary {events boundary : List Event}
    (balanced : Balanced (events ++ boundary))
    (localBus : ∀ e ∈ boundary, e.1.1 ≠ 44) : TreeBalanced events := by
  intro msg
  have hn := balanced (44, msg)
  rw [net_append, net_of_no_key (fun e he h => localBus e he (congrArg Prod.fst h)),
    Fin.add_zero] at hn
  exact hn

private theorem net_filter_tree (events : List Event) (msg : List F) :
    net (events.filter fun e => e.1.1 == 44) (44, msg) = net events (44, msg) := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases h : e.1.1 = 44
    · simp only [List.filter_cons, h, beq_self_eq_true, ite_true, net_cons, ih]
    · have hkey : e.1 ≠ (44, msg) := fun eq => h (congrArg Prod.fst eq)
      simp only [List.filter_cons, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ite_false,
        net_cons, ite_eq_right hkey, ih, Fin.zero_add]

private theorem TreeBalanced.match_request {events : List Event} {msg : List F}
    (balanced : TreeBalanced events) (small : events.length < 2013265921)
    (sent : ((44, msg), (1 : F)) ∈ events) :
    ∃ m : F, ((44, msg), m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  let tree := events.filter fun e => e.1.1 == 44
  have hb : Balanced tree := by
    rintro ⟨bus, msg⟩
    by_cases h : bus = 44
    · subst bus
      exact (net_filter_tree events msg).trans (balanced msg)
    · apply net_of_no_key
      intro e he eq
      have hh := beq_iff_eq.mp (List.mem_filter.mp he).2
      exact h ((congrArg Prod.fst eq).symm.trans hh)
  have he : ((44, msg), (1 : F)) ∈ tree := List.mem_filter.mpr ⟨sent, rfl⟩
  have hlen : tree.length < 2013265921 := Nat.lt_of_le_of_lt (List.length_filter_le _ _) small
  obtain ⟨m, hm, h0, h1⟩ := hb.match_send hlen he
  exact ⟨m, (List.mem_filter.mp hm).1, h0, h1⟩

private theorem candidate_shape {key : OracleCircuit}
    (decoded : Generated.candidateCircuit = some key) :
    key.circuit.shapes[3]? = some ⟨true, 9, [], 8, true⟩ := by
  simp only [Generated.candidateCircuit, Generated.decodeCircuit, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at decoded
  obtain ⟨_, _, _, _, h⟩ := decoded
  cases h
  rfl

/-- AIR 3's required first row binds the exported public value to the logged
empty digest or sends a unit ExportTree request from index zero. -/
theorem exports_public_value {key : OracleCircuit} {params exports : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {log : Log}
    (decoded : Generated.candidateCircuit = some key) (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (publicValue : pvs[3]? = some exports) (setup : SetupLogged params log) :
    Hash log 86 [] exports.toList ∨
      ∃ count : F, ((44, [0, count] ++ exports.toList), (1 : F)) ∈ events := by
  have h3 := (inventory checked).1
  have hi := (List.getElem?_eq_some_iff.mp h3).1
  have ht : 3 < traces.length := (evaluate_guard evaluation).2 ▸ hi
  let t := traces[3]
  have entry : (key.circuit.airs.zip traces)[3]? = some (air3, t) := by
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, h3, List.getElem?_eq_getElem ht, t]
  obtain ⟨outputs, flatten, tables⟩ := evaluate_table_facts _ _ _ _ _ _ evaluation
  obtain ⟨out, shape, pv, height, hout, hs, hp, _, hf⟩ := tables 3 air3 t entry
  have hShape : shape = ⟨true, 9, [], 8, true⟩ := Option.some.inj (hs.symm.trans (candidate_shape decoded))
  have hPV : pv = exports := Option.some.inj (hp.symm.trans publicValue)
  subst shape
  subst pv
  obtain ⟨k, hk⟩ := hf.height_of_required rfl
  obtain ⟨rows, hrows, hsize, hbound⟩ := hf.present k hk
  obtain ⟨rowOut, flat, hrow⟩ := hf.rows
  have h0 : 0 < (t.getD #[]).size := by
    rw [hrows, Option.getD_some, hsize]
    exact Nat.two_pow_pos k
  rcases air3_first_row (hrow 0 h0) rfl hbound setup with empty | ⟨count, sent⟩
  · exact .inl empty
  · refine .inr ⟨count, ?_⟩
    rw [← flatten, List.mem_flatten]
    refine ⟨out, List.mem_of_getElem? hout, ?_⟩
    rw [flat, List.mem_flatMap]
    exact ⟨0, List.mem_range.mpr h0, sent⟩

private inductive Provider (log : Log) (events : List Event) (msg : Digest) : Prop where
  | leaf {index : F} {core : Digest} :
      msg = [index, 1] ++ core → CoreRequested events core → Provider log events msg
  | node {start count leftCount : F} {left right root : Digest} :
      msg = [start, count] ++ root → Hash log 85 [left, right] root →
      ((44, [start, leftCount] ++ left), (1 : F)) ∈ events →
      ((44, [start + leftCount, count - leftCount] ++ right), (1 : F)) ∈ events →
      Provider log events msg

private theorem provider_of_request {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {log : Log} {msg : Digest}
    (decoded : Generated.candidateCircuit = some key) (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : TreeBalanced events) (setup : SetupLogged params log)
    (compress : CompressionRequestsLogged events log)
    (sent : ((44, msg), (1 : F)) ∈ events) : Provider log events msg := by
  obtain ⟨_, _, _, onlyTree, covers⟩ := inventory checked
  have small := Generated.event_bound_of_layout decoded covers evaluation
  obtain ⟨m, matched, notZero, notOne⟩ := balanced.match_request (by omega) sent
  obtain ⟨outputs, tables, flatten⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  obtain ⟨out, hout, hEvent⟩ := List.mem_flatten.mp (flatten ▸ matched)
  obtain ⟨⟨a, t⟩, ha, call⟩ := mapM_mem_out _ _ _ tables _ hout
  obtain ⟨_, _, _, _, _, _, facts⟩ := tableCall_facts _ _ _ _ _ _ _ call
  obtain ⟨rowEvents, outEq, rows⟩ := facts.rows
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp (outEq ▸ hEvent)
  have evaluatedRow := rows i (List.mem_range.mp hi)
  have included : ∀ e ∈ rowEvents i, e ∈ events := by
    intro e he
    rw [← flatten, List.mem_flatten]
    exact ⟨out, hout, outEq ▸ List.mem_flatMap.mpr ⟨i, hi, he⟩⟩
  obtain ⟨it, hit, _, _, _, _, eq⟩ := row_event_mem _ _ _ _ evaluatedRow _ he
  have hitBus : it.bus = 44 := (congrArg (fun e : Event => e.1.1) eq).symm
  rcases onlyTree a (List.of_mem_zip ha).1 it hit hitBus with rfl | rfl | rfl
  · exact ((air3_tree_count evaluatedRow he).elim notZero notOne).elim
  · obtain ⟨index, core, hk, hr⟩ := air4_provider evaluatedRow he notZero
    exact .leaf hk (hr.elim
      (fun ⟨slot, hs⟩ => .inl ⟨slot, included _ hs⟩)
      (fun ⟨index, hs⟩ => .inr ⟨index, included _ hs⟩))
  · obtain ⟨_, _, _, _, _, _, hk, hh, hl, hr⟩ :=
      air5_provider evaluatedRow he notZero notOne included setup compress
    exact .node hk hh hl hr

private theorem hash_of_opening {log : Log} {core root : Digest}
    (opening : L.ExportUnder log core root) :
    ∃ tag : F, ∃ payload : List Digest, (tag = 81 ∨ tag = 85) ∧ Hash log tag payload root := by
  cases opening with
  | leaf h => exact ⟨81, _, .inl rfl, h⟩
  | left h _ | right h _ => exact ⟨85, _, .inr rfl, h⟩

private theorem same_tree_digest {s n s' n' : F} {a b : Digest}
    (h : [s, n] ++ a = [s', n'] ++ b) : a = b :=
  (List.cons.inj (List.cons.inj h).2).2

private theorem core_request_of_opening {log : Log} {events : List Event}
    {core root : Digest} {start count : F}
    (good : ¬ Bad log) (coreLogged : CoreRequestsLogged events log)
    (provider : ∀ msg : Digest, ((44, msg), (1 : F)) ∈ events → Provider log events msg)
    (opening : L.ExportUnder log core root)
    (sent : ((44, [start, count] ++ root), (1 : F)) ∈ events) :
    CoreRequested events core := by
  induction opening generalizing start count with
  | leaf hc =>
    cases provider _ sent with
    | leaf msg he =>
      have eq := same_tree_digest msg
      exact eq.symm ▸ he
    | node msg hn _ _ =>
      have eq := same_tree_digest msg
      rw [← eq] at hn
      exact ((by decide : (81 : F) ≠ 85) (Hash.unique good hc hn).1).elim
  | left hn _ ih =>
    cases provider _ sent with
    | leaf msg he =>
      have eq := same_tree_digest msg
      obtain ⟨_, _, _, hc⟩ := coreLogged _ he
      rw [← eq] at hc
      exact ((by decide : (85 : F) ≠ 81) (Hash.unique good hn hc).1).elim
    | node msg hProvider hl _ =>
      have eq := same_tree_digest msg
      rw [← eq] at hProvider
      have leftEq := (List.cons.inj (Hash.unique good hn hProvider).2).1
      rw [← leftEq] at hl
      exact ih hl
  | right hn _ ih =>
    cases provider _ sent with
    | leaf msg he =>
      have eq := same_tree_digest msg
      obtain ⟨_, _, _, hc⟩ := coreLogged _ he
      rw [← eq] at hc
      exact ((by decide : (85 : F) ≠ 81) (Hash.unique good hn hc).1).elim
    | node msg hProvider _ hr =>
      have eq := same_tree_digest msg
      rw [← eq] at hProvider
      have rightEq := List.singleton_inj.mp (List.cons.inj (Hash.unique good hn hProvider).2).2
      rw [← rightEq] at hr
      exact ih hr

/-- Every authenticated opening of the K public export digest yields a unit
ExportCore or JudgmentExport request for the opened core in the local events. -/
theorem export_request {key : OracleCircuit} {params exports : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {log : Log} {core : Digest}
    (decoded : Generated.candidateCircuit = some key) (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (publicValue : pvs[3]? = some exports) (balanced : TreeBalanced events)
    (setup : SetupLogged params log) (compress : CompressionRequestsLogged events log)
    (coreLogged : CoreRequestsLogged events log) (good : ¬ Bad log)
    (opening : L.ExportUnder log core exports.toList) :
    CoreRequested events core := by
  rcases exports_public_value decoded checked evaluation publicValue setup with he | ⟨count, sent⟩
  · obtain ⟨tag, _, tagEq, hash⟩ := hash_of_opening opening
    have eq := (Hash.unique good he hash).1
    rcases tagEq with rfl | rfl <;> contradiction
  · exact core_request_of_opening good coreLogged
      (fun _ => provider_of_request decoded checked evaluation balanced setup compress) opening sent

end VLean.K.Exports
