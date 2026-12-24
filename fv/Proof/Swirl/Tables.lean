import Spec.Swirl.Expr

set_option autoImplicit false
namespace VLean.Swirl

/-! ## Generic inversion of `List.mapM` in `Option` -/

theorem mapM_cons_some {α β : Type} (f : α → Option β) (x : α) (xs : List α) (ys : List β) :
    (x :: xs).mapM f = some ys ↔
      ∃ y zs, f x = some y ∧ xs.mapM f = some zs ∧ ys = y :: zs := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y, hy, zs, hz, h⟩
    exact ⟨y, zs, hy, hz, (Option.some.inj h).symm⟩
  · rintro ⟨y, zs, hy, hz, rfl⟩
    exact ⟨y, hy, zs, hz, rfl⟩

theorem mapM_nil_some {α β : Type} (f : α → Option β) (ys : List β) :
    ([] : List α).mapM f = some ys ↔ ys = [] := by
  simp [List.mapM_nil, eq_comm]

theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by rw [mapM_nil_some] at h; subst h; rfl
  | x :: xs, ys, h => by
    obtain ⟨y, zs, _, hz, rfl⟩ := (mapM_cons_some f x xs ys).mp h
    simp [mapM_length f xs zs hz]

/-- Position `i` of a successful `mapM` is the image of position `i` of the input. -/
theorem mapM_getElem? {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, f x = some y ∧ ys[i]? = some y
  | [], _, _, i, x, hx => by simp at hx
  | x₀ :: xs, ys, h, i, x, hx => by
    obtain ⟨y₀, zs, hy, hz, rfl⟩ := (mapM_cons_some f x₀ xs ys).mp h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨y₀, hy, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact mapM_getElem? f xs zs hz i x hx

/-- Every output of a successful `mapM` is the image of some input. -/
theorem mapM_mem_out {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by rw [mapM_nil_some] at h; subst h; simp at hy
  | x₀ :: xs, ys, h, y, hy => by
    obtain ⟨y₀, zs, hx, hz, rfl⟩ := (mapM_cons_some f x₀ xs ys).mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x₀, List.mem_cons_self, hx⟩
    · obtain ⟨x, hxm, hfx⟩ := mapM_mem_out f xs zs hz y hy
      exact ⟨x, List.mem_cons_of_mem _ hxm, hfx⟩

/-- Every input of a successful `mapM` has an image among the outputs. -/
theorem mapM_mem_in {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, hx => by simp at hx
  | x₀ :: xs, ys, h, x, hx => by
    obtain ⟨y₀, zs, hy, hz, rfl⟩ := (mapM_cons_some f x₀ xs ys).mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y₀, List.mem_cons_self, hy⟩
    · obtain ⟨y, hym, hfx⟩ := mapM_mem_in f xs zs hz x hx
      exact ⟨y, List.mem_cons_of_mem _ hym, hfx⟩

theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : guard p = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

/-! ## Frames of a trace -/

/-- The frame the backend presents at row `i` of `rows`: the row, its cyclic successor,
the public values, and the first/last flags. -/
def frameAt (rows : Trace) (pvs : Array F) (i : Nat) : Frame :=
  ⟨(rows[i]?).getD #[], (rows[(i + 1) % rows.size]?).getD #[], pvs,
    i == 0, i + 1 == rows.size⟩

theorem frameAt_cur (rows : Trace) (pvs : Array F) (i : Nat) (hi : i < rows.size) :
    (frameAt rows pvs i).cur = rows[i] := by
  simp [frameAt, Array.getElem?_eq_getElem hi]

theorem frameAt_next (rows : Trace) (pvs : Array F) (i : Nat) (hi : i < rows.size) :
    (frameAt rows pvs i).next = rows[(i + 1) % rows.size]'(Nat.mod_lt _ (by omega)) := by
  simp [frameAt, Array.getElem?_eq_getElem (Nat.mod_lt _ (by omega) : (i + 1) % rows.size < rows.size)]

theorem frameAt_pv (rows : Trace) (pvs : Array F) (i : Nat) :
    (frameAt rows pvs i).pv = pvs := rfl

theorem frameAt_first (rows : Trace) (pvs : Array F) (i : Nat) :
    (frameAt rows pvs i).first = (i == 0) := rfl

theorem frameAt_last (rows : Trace) (pvs : Array F) (i : Nat) :
    (frameAt rows pvs i).last = (i + 1 == rows.size) := rfl

/-! ## Rows -/

/-- The event contributed by one interaction on a frame. -/
def interactionEvent (params : Array F) (r : Frame) (i : Interaction) : Option Event := do
  let message ← i.message.mapM (eval params r)
  let count ← eval params r i.count
  return ((i.bus, message), count)

theorem interactionEvent_some (params : Array F) (r : Frame) (it : Interaction) (e : Event) :
    interactionEvent params r it = some e ↔
      ∃ msg cnt, it.message.mapM (eval params r) = some msg ∧
        eval params r it.count = some cnt ∧ e = ((it.bus, msg), cnt) := by
  simp only [interactionEvent, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨msg, hm, cnt, hc, h⟩
    exact ⟨msg, cnt, hm, hc, (Option.some.inj h).symm⟩
  · rintro ⟨msg, cnt, hm, hc, rfl⟩
    exact ⟨msg, hm, cnt, hc, rfl⟩

theorem row_inv (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) :
    (a.zeros.all fun e => eval params r e == some 0) = true ∧
      a.interactions.mapM (interactionEvent params r) = some es := by
  simp only [row, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, hm⟩ := h
  exact ⟨guard_some hg, hm⟩

theorem row_zero (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) (e : Expr) (he : e ∈ a.zeros) :
    eval params r e = some 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp (row_inv a params r es h).1 e he)

theorem row_length (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) : es.length = a.interactions.length :=
  mapM_length _ _ _ (row_inv a params r es h).2

/-- The `j`-th event of a row is the event of the `j`-th interaction. -/
theorem row_interaction_at (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) (j : Nat) (it : Interaction)
    (hj : a.interactions[j]? = some it) :
    ∃ msg cnt, it.message.mapM (eval params r) = some msg ∧
      eval params r it.count = some cnt ∧ es[j]? = some ((it.bus, msg), cnt) := by
  obtain ⟨e, he, hes⟩ := mapM_getElem? _ _ _ (row_inv a params r es h).2 j it hj
  obtain ⟨msg, cnt, hm, hc, rfl⟩ := (interactionEvent_some params r it e).mp he
  exact ⟨msg, cnt, hm, hc, hes⟩

/-- Every interaction of the AIR yields an event of the row. -/
theorem row_interaction (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) (it : Interaction) (hit : it ∈ a.interactions) :
    ∃ msg cnt, it.message.mapM (eval params r) = some msg ∧
      eval params r it.count = some cnt ∧ ((it.bus, msg), cnt) ∈ es := by
  obtain ⟨e, hem, he⟩ := mapM_mem_in _ _ _ (row_inv a params r es h).2 it hit
  obtain ⟨msg, cnt, hm, hc, rfl⟩ := (interactionEvent_some params r it e).mp he
  exact ⟨msg, cnt, hm, hc, hem⟩

/-- Every event of a row comes from an interaction of the AIR. -/
theorem row_event_mem (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) (e : Event) (he : e ∈ es) :
    ∃ it ∈ a.interactions, ∃ msg cnt, it.message.mapM (eval params r) = some msg ∧
      eval params r it.count = some cnt ∧ e = ((it.bus, msg), cnt) := by
  obtain ⟨it, hit, hf⟩ := mapM_mem_out _ _ _ (row_inv a params r es h).2 e he
  obtain ⟨msg, cnt, hm, hc, rfl⟩ := (interactionEvent_some params r it e).mp hf
  exact ⟨it, hit, msg, cnt, hm, hc, rfl⟩

/-! ## Tables -/

/-- What a successful `table a s params pvs h t = some es` says, with `rows := t.getD #[]`. -/
structure TableFacts (a : Air) (s : AirShape) (params pvs : Array F)
    (h : Option Nat) (t : Option Trace) (es : List Event) : Prop where
  /-- Cached partitions are not modeled. -/
  cached : s.cachedWidths = []
  /-- Every row has the common width. -/
  width : ∀ r ∈ t.getD #[], r.size = s.commonWidth
  /-- An absent height means an absent trace, a non-required AIR, no public values and no events. -/
  absent : h = none → t = none ∧ s.required = false ∧ pvs = #[] ∧ es = []
  /-- A present height `2 ^ k` means a trace of that many rows and public values of the AIR's arity. -/
  present : ∀ k, h = some k →
    ∃ rows, t = some rows ∧ rows.size = 2 ^ k ∧ pvs.size = s.arity
  /-- The events are the concatenation of the events of the rows, taken in order. -/
  rows : ∃ events : Nat → List Event,
    es = (List.range (t.getD #[]).size).flatMap events ∧
    ∀ i, i < (t.getD #[]).size →
      row a params (frameAt (t.getD #[]) pvs i) = some (events i)

theorem flatten_eq_flatMap_range {α : Type} (l : List (List α)) :
    l.flatten = (List.range l.length).flatMap (fun i => (l[i]?).getD []) := by
  have : (List.range l.length).map (fun i => (l[i]?).getD []) = l := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h2]
  simp only [List.flatMap, this]

theorem table_facts (a : Air) (s : AirShape) (params pvs : Array F) (h : Option Nat)
    (t : Option Trace) (es : List Event) (hs : table a s params pvs h t = some es) :
    TableFacts a s params pvs h t es := by
  unfold table at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, hg, hs⟩ := hs
  have hc : s.cachedWidths = [] := List.isEmpty_iff.mp (guard_some hg)
  cases h with
  | none =>
    cases t with
    | none =>
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨_, hg2, hs⟩ := hs
      have hb := guard_some hg2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      have hes : es = [] := (Option.some.inj hs).symm
      exact ⟨hc, by simp, fun _ => ⟨rfl, hb.1, Array.isEmpty_iff.mp hb.2, hes⟩,
        (fun _ hk => nomatch hk), ⟨fun _ => [], by simp [hes], by simp⟩⟩
    | some rows => simp at hs
  | some k =>
    cases t with
    | none => simp at hs
    | some rows =>
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨_, hg2, _, hg3, evs, hm, hes⟩ := hs
      have hb := guard_some hg2
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      have hw := Array.all_eq_true_iff_forall_mem.mp (guard_some hg3)
      have hes : evs.flatten = es := Option.some.inj hes
      have hlen : evs.length = 2 ^ k := by
        rw [mapM_length _ _ _ hm, List.length_range]
      refine ⟨hc, ?_, (fun hk => nomatch hk), ?_, ?_⟩
      · intro r hr
        exact beq_iff_eq.mp (hw r (by simpa using hr))
      · intro k' hk'
        cases hk'
        exact ⟨rows, rfl, hb.1, hb.2⟩
      · refine ⟨fun i => (evs[i]?).getD [], ?_, ?_⟩
        · simp only [Option.getD_some]
          rw [hb.1, ← hlen, ← flatten_eq_flatMap_range, hes]
        · intro i hi
          simp only [Option.getD_some] at hi ⊢
          rw [hb.1] at hi
          obtain ⟨y, hy, hevs⟩ := mapM_getElem? _ _ _ hm i i (List.getElem?_range hi)
          simp only [Option.bind_eq_some_iff] at hy
          obtain ⟨cur, hcur, next, hnext, hrow⟩ := hy
          rw [hevs]
          have hf : frameAt rows pvs i =
              ⟨cur, next, pvs, i == 0, i + 1 == 2 ^ k⟩ := by
            simp [frameAt, hb.1, hcur, hnext]
          rw [hf]
          simpa using hrow

/-- Every event of a table comes from some row, through some frame of the trace. -/
theorem table_event_mem (a : Air) (s : AirShape) (params pvs : Array F) (h : Option Nat)
    (t : Option Trace) (es : List Event) (hf : TableFacts a s params pvs h t es)
    (e : Event) (he : e ∈ es) :
    ∃ i, i < (t.getD #[]).size ∧ ∃ evs, e ∈ evs ∧
      row a params (frameAt (t.getD #[]) pvs i) = some evs := by
  obtain ⟨events, hes, hrow⟩ := hf.rows
  rw [hes, List.mem_flatMap] at he
  obtain ⟨i, hi, hei⟩ := he
  have hi' := List.mem_range.mp hi
  exact ⟨i, hi', events i, hei, hrow i hi'⟩

/-- Every event of a table is the event of an interaction of the AIR at some row. -/
theorem table_event_interaction (a : Air) (s : AirShape) (params pvs : Array F)
    (h : Option Nat) (t : Option Trace) (es : List Event) (hf : TableFacts a s params pvs h t es)
    (e : Event) (he : e ∈ es) :
    ∃ i, i < (t.getD #[]).size ∧ ∃ it ∈ a.interactions, ∃ msg cnt,
      it.message.mapM (eval params (frameAt (t.getD #[]) pvs i)) = some msg ∧
      eval params (frameAt (t.getD #[]) pvs i) it.count = some cnt ∧
      e = ((it.bus, msg), cnt) := by
  obtain ⟨i, hi, evs, hev, hrow⟩ := table_event_mem a s params pvs h t es hf e he
  obtain ⟨it, hit, msg, cnt, hm, hc, rfl⟩ := row_event_mem a params _ evs hrow e hev
  exact ⟨i, hi, it, hit, msg, cnt, hm, hc, rfl⟩

/-- Every interaction of the AIR at every row of the trace yields an event of the table. -/
theorem table_interaction_mem (a : Air) (s : AirShape) (params pvs : Array F)
    (h : Option Nat) (t : Option Trace) (es : List Event) (hf : TableFacts a s params pvs h t es)
    (i : Nat) (hi : i < (t.getD #[]).size) (it : Interaction) (hit : it ∈ a.interactions) :
    ∃ msg cnt, it.message.mapM (eval params (frameAt (t.getD #[]) pvs i)) = some msg ∧
      eval params (frameAt (t.getD #[]) pvs i) it.count = some cnt ∧
      ((it.bus, msg), cnt) ∈ es := by
  obtain ⟨events, hes, hrow⟩ := hf.rows
  obtain ⟨msg, cnt, hm, hc, hmem⟩ := row_interaction a params _ _ (hrow i hi) it hit
  refine ⟨msg, cnt, hm, hc, ?_⟩
  rw [hes, List.mem_flatMap]
  exact ⟨i, List.mem_range.mpr hi, hmem⟩

/-- Every zero constraint of the AIR holds at every row of the trace. -/
theorem table_zero (a : Air) (s : AirShape) (params pvs : Array F) (h : Option Nat)
    (t : Option Trace) (es : List Event) (hf : TableFacts a s params pvs h t es)
    (i : Nat) (hi : i < (t.getD #[]).size) (e : Expr) (he : e ∈ a.zeros) :
    eval params (frameAt (t.getD #[]) pvs i) e = some 0 := by
  obtain ⟨events, _, hrow⟩ := hf.rows
  exact row_zero a params _ _ (hrow i hi) e he

/-- A required AIR has a height. -/
theorem TableFacts.height_of_required {a : Air} {s : AirShape} {params pvs : Array F}
    {h : Option Nat} {t : Option Trace} {es : List Event}
    (hf : TableFacts a s params pvs h t es) (hr : s.required = true) : ∃ k, h = some k := by
  cases h with
  | none => have := (hf.absent rfl).2.1; simp [hr] at this
  | some k => exact ⟨k, rfl⟩

/-! ## Circuit evaluation -/

/-- The ordered table calls performed by circuit evaluation. -/
def tableCall (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (entry : Air × Option Trace) : Option (List Event) := do
  table entry.1 (← c.shapes[entry.1.id]?) params (← pvs[entry.1.id]?)
    (← heights[entry.1.id]?) entry.2

/-- The guard checks the shape of the whole key and the number of local traces. -/
theorem evaluate_guard {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {events : List Event}
    (h : evaluate c params pvs heights witness = some events) :
    checkShape c pvs heights = true ∧ c.airs.length = witness.length := by
  simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, _⟩ := h
  simpa using guard_some hg

theorem checkShape_height {c : Circuit} {pvs : List (Array F)} {heights : List (Option Nat)}
    (hs : checkShape c pvs heights = true) {i k : Nat}
    (hi : heights[i]? = some (some k)) : k ≤ c.maxLog := by
  simp only [checkShape, Bool.and_eq_true, beq_iff_eq] at hs
  have hshapes := hs.1.1.1.1.2
  have hpvs := hs.1.1.1.2
  have hentries := hs.1.2
  obtain ⟨hi', hk⟩ := List.getElem?_eq_some_iff.mp hi
  have hsi : i < c.shapes.length := by omega
  have hpi : i < pvs.length := by omega
  let entry := (c.shapes[i], some k, pvs[i])
  have he : entry ∈ c.shapes.zip (heights.zip pvs) := by
    apply List.mem_of_getElem? (i := i)
    simp [entry, List.zip_eq_zipWith, List.getElem?_zipWith, hi,
      List.getElem?_eq_getElem hsi, List.getElem?_eq_getElem hpi]
  have h := List.all_eq_true.mp hentries entry he
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem evaluate_tables (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (es : List Event)
    (h : evaluate c params pvs heights witness = some es) :
    ∃ outputs, (c.airs.zip witness).mapM (tableCall c params pvs heights) = some outputs ∧
      outputs.flatten = es := by
  simp only [evaluate, Bool.and_eq_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, outputs, hm, he⟩ := h
  refine ⟨outputs, ?_, by simpa using he⟩
  change (c.airs.zip witness).mapM (fun x => tableCall c params pvs heights x) = some outputs
  simpa only [tableCall, Option.bind_eq_bind] using hm

/-- A successful table call: the shape, public values and height of its AIR, and its facts. -/
theorem tableCall_facts (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (a : Air) (t : Option Trace) (es : List Event)
    (h : tableCall c params pvs heights (a, t) = some es) :
    ∃ s pv ht, c.shapes[a.id]? = some s ∧ pvs[a.id]? = some pv ∧ heights[a.id]? = some ht ∧
      TableFacts a s params pv ht t es := by
  simp only [tableCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, pv, hpv, ht, hht, htab⟩ := h
  exact ⟨s, pv, ht, hs, hpv, hht, table_facts a s params pv ht t es htab⟩

/-- A successful circuit evaluation: its events are the concatenation of the outputs of its
table calls, and the `j`-th output belongs to the `j`-th AIR with its trace. -/
theorem evaluate_table_facts (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (es : List Event)
    (h : evaluate c params pvs heights witness = some es) :
    ∃ outputs : List (List Event), outputs.flatten = es ∧
      ∀ (j : Nat) (a : Air) (t : Option Trace), (c.airs.zip witness)[j]? = some (a, t) →
        ∃ out s pv ht, outputs[j]? = some out ∧ c.shapes[a.id]? = some s ∧
          pvs[a.id]? = some pv ∧ heights[a.id]? = some ht ∧ TableFacts a s params pv ht t out := by
  obtain ⟨outputs, hm, hf⟩ := evaluate_tables c params pvs heights witness es h
  refine ⟨outputs, hf, fun j a t hj => ?_⟩
  obtain ⟨out, hout, houts⟩ := mapM_getElem? _ _ _ hm j (a, t) hj
  obtain ⟨s, pv, ht, hs, hpv, hht, hfacts⟩ := tableCall_facts c params pvs heights a t out hout
  exact ⟨out, s, pv, ht, houts, hs, hpv, hht, hfacts⟩

end VLean.Swirl
