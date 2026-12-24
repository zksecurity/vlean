import Proof.K.Expressions.Rows

/-! The rows of an evaluated batch, with their positions, and the pairing of
requests and single provisions on a balanced bus.

`Balanced` compares sums of counts, so a unit request only shows that some
provider exists. On a bus where every count is zero, one or minus one the
number of requests of a message equals the number of its provisions. The
positions of the events distinguish two provisions of the same message, and
this is what the uniqueness of the header rows and of the table entries
rests on. -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl Expressions

/-- The position of an event: the AIR in key order, the row of its trace and
the interaction register. -/
structure Site where
  air : Nat
  row : Nat
  register : Nat
  deriving DecidableEq

/-- Row `j` of the AIR at position `i` of the key, in the evaluated traces. -/
def RowAt (key : OracleCircuit) (pvs : List (Array F)) (traces : List (Option Trace))
    (i j : Nat) (a : Air) (r : Frame) : Prop :=
  key.circuit.airs[i]? = some a ∧ ∃ trace pv, traces[i]? = some (some trace) ∧
    pvs[a.id]? = some pv ∧ j < trace.size ∧ r = frameAt trace pv j

/-- The interaction at this site emits this event. -/
def Emits (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (s : Site) (e : Event) : Prop :=
  ∃ a r it, RowAt key pvs traces s.air s.row a r ∧ a.interactions[s.register]? = some it ∧
    emit params r it = e

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem RowAt.unique {i j : Nat} {a a' : Air} {r r' : Frame}
    (h : RowAt key pvs traces i j a r) (h' : RowAt key pvs traces i j a' r') : a = a' ∧ r = r' := by
  obtain ⟨airAt, trace, pv, traceAt, pvAt, _, rfl⟩ := h
  obtain ⟨airAt', trace', pv', traceAt', pvAt', _, rfl⟩ := h'
  cases Option.some.inj (airAt.symm.trans airAt')
  cases Option.some.inj (Option.some.inj (traceAt.symm.trans traceAt'))
  cases Option.some.inj (pvAt.symm.trans pvAt')
  exact ⟨rfl, rfl⟩

theorem RowAt.checked {i j : Nat} {a : Air} {r : Frame} (h : RowAt key pvs traces i j a r)
    (evaluation : evaluate key.circuit params pvs heights traces = some events) :
    ∃ out, row a params r = some out ∧ ∀ e ∈ out, e ∈ events := by
  obtain ⟨airAt, trace, pv, traceAt, pvAt, hj, rfl⟩ := h
  exact Range.evaluated_row evaluation airAt traceAt pvAt hj

private theorem getD_map {α : Type} (l : List α) (f : α → Event) (d : Event) :
    (List.range l.length).map (fun n => (l[n]?.map f).getD d) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < l.length := by simpa using h2
    simp [List.getElem?_eq_getElem hi]

private theorem nodup_flatMap_range {α : Type} (n : Nat) (f : Nat → List α)
    (each : ∀ i, (f i).Nodup) (apart : ∀ i j x, x ∈ f i → x ∈ f j → i = j) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun i _ => each i, List.Pairwise.imp ?_ List.nodup_range⟩
  intro i j ne x hx y hy eq
  subst eq
  exact ne (apart i j x hx hy)

/-- The events of an evaluation listed with their sites, each site once. -/
theorem sites_of_evaluate (evaluation : evaluate key.circuit params pvs heights traces = some events) :
    ∃ sites : List (Site × Event), sites.map Prod.snd = events ∧ (sites.map Prod.fst).Nodup ∧
      ∀ s e, (s, e) ∈ sites ↔ Emits key params pvs traces s e := by
  classical
  obtain ⟨outputs, mapped, flat⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  have lengths := mapM_length _ _ _ mapped
  -- Each table output is the list of the emissions of its rows.
  have facts : ∀ (i : Nat) (a : Air) (t : Option Trace), (key.circuit.airs.zip traces)[i]? = some (a, t) →
      ∃ pv, pvs[a.id]? = some pv ∧ outputs[i]? = some
        ((List.range (t.getD #[]).size).flatMap fun j =>
          a.interactions.map (emit params (frameAt (t.getD #[]) pv j))) := by
    intro i a t at_
    obtain ⟨out, call, outAt⟩ := mapM_getElem? _ _ _ mapped i (a, t) at_
    obtain ⟨_, pv, _, _, pvAt, _, table⟩ := tableCall_facts _ _ _ _ _ _ _ call
    obtain ⟨rows, eq, each⟩ := table.rows
    refine ⟨pv, pvAt, ?_⟩
    rw [outAt, eq]
    congr 1
    rw [List.flatMap, List.flatMap]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact (row_total (each j (List.mem_range.mp hj))).2
  let airOf : Nat → Option (Air × Option Trace) := fun i => (key.circuit.airs.zip traces)[i]?
  let pvOf : Air → Array F := fun a => (pvs[a.id]?).getD #[]
  let zero : Event := ((0, []), 0)
  let size : Nat → Nat := fun i => ((airOf i).map fun x => (x.2.getD #[]).size).getD 0
  let width : Nat → Nat := fun i => ((airOf i).map fun x => x.1.interactions.length).getD 0
  let event : Nat → Nat → Nat → Event := fun i j n =>
    ((airOf i).map fun x =>
      ((x.1.interactions[n]?).map (emit params (frameAt (x.2.getD #[]) (pvOf x.1) j))).getD zero).getD zero
  let rowSites : Nat → Nat → List (Site × Event) := fun i j =>
    (List.range (width i)).map fun n => (⟨i, j, n⟩, event i j n)
  let airSites : Nat → List (Site × Event) := fun i => (List.range (size i)).flatMap (rowSites i)
  refine ⟨(List.range outputs.length).flatMap airSites, ?_, ?_, ?_⟩
  · rw [← flat, flatten_eq_flatMap_range outputs, List.map_flatMap, List.flatMap, List.flatMap]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi : i < (key.circuit.airs.zip traces).length := by
      rw [← lengths]; exact List.mem_range.mp hi
    have at_ : airOf i = some (key.circuit.airs.zip traces)[i] := List.getElem?_eq_getElem hi
    generalize (key.circuit.airs.zip traces)[i] = x at at_
    obtain ⟨a, t⟩ := x
    obtain ⟨pv, pvAt, outAt⟩ := facts i a t at_
    rw [outAt, Option.getD_some]
    simp only [airSites, List.map_flatMap, rowSites, List.map_map, Function.comp_def, size, width,
      event, at_, Option.map_some, Option.getD_some, getD_map, pvOf, pvAt]
  · rw [List.map_flatMap]
    apply nodup_flatMap_range
    · intro i
      simp only [airSites, List.map_flatMap]
      apply nodup_flatMap_range
      · intro j
        simp only [rowSites, List.map_map, Function.comp_def]
        rw [List.Nodup, List.pairwise_map]
        exact List.Pairwise.imp (fun ne eq => ne (congrArg Site.register eq)) List.nodup_range
      · intro j j' x hx hx'
        simp only [rowSites, List.map_map, Function.comp_def, List.mem_map] at hx hx'
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, eq⟩ := hx'
        exact (congrArg Site.row eq).symm
    · intro i i' x hx hx'
      simp only [airSites, rowSites, List.map_flatMap, List.map_map, Function.comp_def,
        List.mem_flatMap, List.mem_map] at hx hx'
      obtain ⟨_, _, _, _, rfl⟩ := hx
      obtain ⟨_, _, _, _, eq⟩ := hx'
      exact (congrArg Site.air eq).symm
  · intro s e
    simp only [airSites, rowSites, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, hj, n, hn, rfl, rfl⟩
      have hi : i < (key.circuit.airs.zip traces).length := by rwa [← lengths]
      have at_ : airOf i = some (key.circuit.airs.zip traces)[i] := List.getElem?_eq_getElem hi
      generalize hx : (key.circuit.airs.zip traces)[i] = x at at_
      obtain ⟨a, t⟩ := x
      obtain ⟨pv, pvAt, _⟩ := facts i a t at_
      simp only [size, width, at_, Option.map_some, Option.getD_some] at hj hn
      obtain ⟨airAt, traceAt⟩ := List.getElem?_zip_eq_some.mp at_
      cases t with
      | none => simp at hj
      | some trace =>
        refine ⟨a, frameAt trace pv j, a.interactions[n], ⟨airAt, trace, pv, traceAt, pvAt, hj, rfl⟩,
          List.getElem?_eq_getElem hn, ?_⟩
        simp only [event, at_, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hn, pvOf, pvAt]
    · rintro ⟨a, r, it, ⟨airAt, trace, pv, traceAt, pvAt, hj, rfl⟩, itAt, rfl⟩
      have at_ : airOf s.air = some (a, some trace) := List.getElem?_zip_eq_some.mpr ⟨airAt, traceAt⟩
      have hi : s.air < outputs.length := by
        rw [lengths]; exact (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨s.air, hi, s.row, ?_, s.register, ?_, rfl, ?_⟩
      · simpa only [size, at_, Option.map_some, Option.getD_some] using hj
      · simpa only [width, at_, Option.map_some, Option.getD_some] using (List.getElem?_eq_some_iff.mp itAt).1
      · simp only [event, at_, Option.map_some, Option.getD_some, itAt, pvOf, pvAt]

theorem Emits.mem (evaluation : evaluate key.circuit params pvs heights traces = some events)
    {s : Site} {e : Event} (h : Emits key params pvs traces s e) : e ∈ events := by
  obtain ⟨sites, eq, _, all⟩ := sites_of_evaluate evaluation
  exact eq ▸ List.mem_map.mpr ⟨_, (all s e).mpr h, rfl⟩

theorem emits_of_mem (evaluation : evaluate key.circuit params pvs heights traces = some events)
    {e : Event} (h : e ∈ events) : ∃ s, Emits key params pvs traces s e := by
  obtain ⟨sites, eq, _, all⟩ := sites_of_evaluate evaluation
  obtain ⟨⟨s, _⟩, mem, rfl⟩ := List.mem_map.mp (eq ▸ h)
  exact ⟨s, (all s _).mp mem⟩

/-! ## Counting -/

/-- Every event on the bus has count zero, one or minus one. -/
def Single (events : List Event) (bus : Nat) : Prop :=
  ∀ e ∈ events, e.1.1 = bus → e.2 = 0 ∨ e.2 = 1 ∨ e.2 = -1

private theorem net_single (k : Key) (es : List Event)
    (single : ∀ e ∈ es, e.1 = k → e.2 = 0 ∨ e.2 = 1 ∨ e.2 = -1) :
    net es k + ofNat (es.count (k, -1)) = ofNat (es.count (k, 1)) := by
  have succ (n : Nat) : ofNat (n+1) = ofNat n + 1 := by
    apply Fin.ext
    simp only [ofNat, Fin.val_add, Fin.val_ofNat]
    change _ = (n % 2013265921 + 1) % 2013265921
    omega
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih := ih fun x hx => single x (List.mem_cons_of_mem _ hx)
    rw [net_cons, List.count_cons, List.count_cons]
    by_cases same : e.1 = k
    · obtain ⟨m, x⟩ := e
      cases same
      rcases single _ List.mem_cons_self rfl with zero | one | minus
      · cases zero
        have h1 : ((m, (0 : F)) == (m, -1)) = false := by simp
        have h2 : ((m, (0 : F)) == (m, 1)) = false := by simp
        grind
      · cases one
        have h1 : ((m, (1 : F)) == (m, -1)) = false := by simp; decide
        grind
      · cases minus
        have h2 : ((m, (-1 : F)) == (m, 1)) = false := by simp; decide
        grind
    · have h (x : F) : (e == (k, x)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun eq => same (congrArg Prod.fst eq)
      simp only [h, same, ite_false, Bool.false_eq_true, Nat.add_zero]
      grind

/-- A message on a single-count bus is requested as often as it is provided. -/
theorem count_eq (batch : Batch key params pvs heights traces events) {bus : Nat}
    (single : Single events bus) (internal : bus ≠ 2) (msg : List F) :
    events.count ((bus, msg), 1) = events.count ((bus, msg), -1) := by
  obtain ⟨boundary, balanced, onlyTwo⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have small := Generated.event_bound layout batch.evaluation
  have quiet : ∀ es : List Event, (∀ e ∈ es, e.1.1 = 2) → net es (bus, msg) = 0 := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      intro h
      have ne : e.1 ≠ (bus, msg) := fun eq =>
        internal ((congrArg Prod.fst eq).symm.trans (h e List.mem_cons_self))
      rw [net_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
      simp only [ne, ite_false]
      rfl
  have total := balanced (bus, msg)
  rw [net_append, quiet boundary onlyTwo] at total
  have eq := net_single (bus, msg) events fun e mem same =>
    single e mem (congrArg Prod.fst same)
  have zero : net events (bus, msg) = 0 := by grind
  rw [zero] at eq
  have vals := congrArg Fin.val (show ofNat _ = ofNat _ by simpa using eq)
  have b1 := List.count_le_length (a := ((bus, msg), (1 : F))) (l := events)
  have b2 := List.count_le_length (a := ((bus, msg), (-1 : F))) (l := events)
  simp only [ofNat, Fin.val_ofNat] at vals
  omega

private theorem count_sites {sites : List (Site × Event)} (nodup : (sites.map Prod.fst).Nodup) (e : Event) :
    (1 ≤ (sites.map Prod.snd).count e ↔ ∃ s, (s, e) ∈ sites) ∧
    ((sites.map Prod.snd).count e ≤ 1 ↔ ∀ s s', (s, e) ∈ sites → (s', e) ∈ sites → s = s') := by
  induction sites with
  | nil => simp
  | cons x sites ih =>
    obtain ⟨s, x⟩ := x
    simp only [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨some_, most⟩ := ih nodup.2
    have away : ∀ y, (s, y) ∉ sites := fun y mem => nodup.1 (List.mem_map_of_mem (f := Prod.fst) mem)
    rw [List.map_cons, List.count_cons]
    by_cases same : x = e
    · subst same
      simp only [beq_self_eq_true, ite_true]
      refine ⟨⟨fun _ => ⟨s, List.mem_cons_self⟩, fun _ => by omega⟩, ?_, ?_⟩
      · intro le s1 s2 h1 h2
        have none : ¬ ∃ s, (s, x) ∈ sites := fun h => by have := some_.mpr h; omega
        rcases List.mem_cons.mp h1 with e1 | m1
        · rcases List.mem_cons.mp h2 with e2 | m2
          · cases e1; cases e2; rfl
          · exact (none ⟨_, m2⟩).elim
        · exact (none ⟨_, m1⟩).elim
      · intro all
        by_contra big
        obtain ⟨s', mem⟩ := some_.mp (by omega)
        have := all s s' List.mem_cons_self (List.mem_cons_of_mem _ mem)
        exact away x (this ▸ mem)
    · have : (x == e) = false := by simpa using same
      simp only [this, Bool.false_eq_true, ite_false, Nat.add_zero, List.mem_cons, Prod.mk.injEq,
        fun s' => show ¬ (s' = s ∧ e = x) from fun h => same h.2.symm, false_or]
      exact ⟨some_, most⟩

variable {bus : Nat} {msg : List F}

/-- On a balanced single-count bus a requested message has a provider. -/
theorem provided_of_requested (batch : Batch key params pvs heights traces events)
    (single : Single events bus) (internal : bus ≠ 2) {s : Site}
    (request : Emits key params pvs traces s ((bus, msg), 1)) :
    ∃ s', Emits key params pvs traces s' ((bus, msg), -1) := by
  obtain ⟨sites, eq, nodup, all⟩ := sites_of_evaluate batch.evaluation
  have counts := count_eq batch single internal msg
  rw [← eq] at counts
  obtain ⟨s', mem⟩ := (count_sites nodup ((bus, msg), (-1 : F))).1.mp
    (counts ▸ (count_sites nodup ((bus, msg), (1 : F))).1.mpr ⟨s, (all _ _).mpr request⟩)
  exact ⟨s', (all _ _).mp mem⟩

/-- On a balanced single-count bus a provided message is requested. -/
theorem requested_of_provided (batch : Batch key params pvs heights traces events)
    (single : Single events bus) (internal : bus ≠ 2) {s : Site}
    (provider : Emits key params pvs traces s ((bus, msg), -1)) :
    ∃ s', Emits key params pvs traces s' ((bus, msg), 1) := by
  obtain ⟨sites, eq, nodup, all⟩ := sites_of_evaluate batch.evaluation
  have counts := count_eq batch single internal msg
  rw [← eq] at counts
  obtain ⟨s', mem⟩ := (count_sites nodup ((bus, msg), (1 : F))).1.mp
    (counts ▸ (count_sites nodup ((bus, msg), (-1 : F))).1.mpr ⟨s, (all _ _).mpr provider⟩)
  exact ⟨s', (all _ _).mp mem⟩

/-- If one site at most provides the message, one site at most requests it. -/
theorem request_unique (batch : Batch key params pvs heights traces events)
    (single : Single events bus) (internal : bus ≠ 2)
    (once : ∀ s s', Emits key params pvs traces s ((bus, msg), -1) →
      Emits key params pvs traces s' ((bus, msg), -1) → s = s') {s s' : Site}
    (left : Emits key params pvs traces s ((bus, msg), 1))
    (right : Emits key params pvs traces s' ((bus, msg), 1)) : s = s' := by
  obtain ⟨sites, eq, nodup, all⟩ := sites_of_evaluate batch.evaluation
  have counts := count_eq batch single internal msg
  rw [← eq] at counts
  exact (count_sites nodup ((bus, msg), (1 : F))).2.mp
    (counts ▸ (count_sites nodup ((bus, msg), (-1 : F))).2.mpr
      fun s s' h h' => once s s' ((all _ _).mp h) ((all _ _).mp h'))
    s s' ((all _ _).mpr left) ((all _ _).mpr right)

/-- If one site at most requests the message, one site at most provides it. -/
theorem provider_unique (batch : Batch key params pvs heights traces events)
    (single : Single events bus) (internal : bus ≠ 2)
    (once : ∀ s s', Emits key params pvs traces s ((bus, msg), 1) →
      Emits key params pvs traces s' ((bus, msg), 1) → s = s') {s s' : Site}
    (left : Emits key params pvs traces s ((bus, msg), -1))
    (right : Emits key params pvs traces s' ((bus, msg), -1)) : s = s' := by
  obtain ⟨sites, eq, nodup, all⟩ := sites_of_evaluate batch.evaluation
  have counts := count_eq batch single internal msg
  rw [← eq] at counts
  exact (count_sites nodup ((bus, msg), (-1 : F))).2.mp
    (counts ▸ (count_sites nodup ((bus, msg), (1 : F))).2.mpr
      fun s s' h h' => once s s' ((all _ _).mp h) ((all _ _).mp h'))
    s s' ((all _ _).mpr left) ((all _ _).mpr right)

end VLean.K.Nested.Header
