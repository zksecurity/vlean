import Proof.J0.Ports

/-!
The events a verifier exposes for a child proof: their shape, and what a row that reads them
learns. Reading every limb of a public value block recovers that block, because the index limb
`ofNat i` is injective on the lengths involved.
-/

set_option autoImplicit false
namespace VLean.J0
open Swirl

private theorem ofNat_val (i : Nat) (h : i < 2013265921) : (ofNat i).val = i := by
  simp [ofNat, Fin.ofNat, Nat.mod_eq_of_lt h]

private theorem ofNat_inj {i j : Nat} (hi : i < 2013265921) (hj : j < 2013265921)
    (h : ofNat i = ofNat j) : i = j := by
  have := congrArg Fin.val h
  rwa [ofNat_val i hi, ofNat_val j hj] at this

private theorem ofNat_zero : ofNat 0 = (0 : F) := rfl

private theorem zero_ne_one : (0 : F) ≠ 1 := by decide

/-! ## Shape of the events -/

private theorem mem_pvEvents {slot air : F} {xs : List F} {e : Event}
    (h : e ∈ pvEvents slot air xs) :
    ∃ (j : Nat) (v : F), xs[j]? = some v ∧ e = ((15, [slot, air, ofNat j, v]), 1) := by
  unfold pvEvents at h
  obtain ⟨⟨v, j⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨j, v, List.mem_zipIdx_iff_getElem?.mp hm, rfl⟩

private theorem mem_events {c : Child} {slot : F} {e : Event} (h : e ∈ c.events slot) :
    (∃ (j : Nat) (v : F), c.keyValues[j]? = some v ∧
      e = ((15, [slot, 0, ofNat j, v]), 1)) ∨
    (∃ (j : Nat) (v : F), c.roots.values[j]? = some v ∧
      e = ((15, [slot, 1, ofNat j, v]), 1)) ∨
    e = ((35, [slot, 3, 0, 0] ++ c.cache), 1) ∨ e = ((36, slot :: c.preHash), 1) := by
  simp only [Child.events, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | h) | h | h
  · exact .inl (mem_pvEvents h)
  · exact .inr (.inl (mem_pvEvents h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

private theorem mem_childEvents {a : Child} {b : Option Child} {e : Event}
    (h : e ∈ childEvents a b) : e ∈ a.events 0 ∨ ∃ c, b = some c ∧ e ∈ c.events 1 := by
  simp only [childEvents, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨c, hc, he⟩
  · exact .inl h
  · cases b with
    | none => simp at hc
    | some d =>
      simp only [Option.toList, List.mem_singleton] at hc
      subst hc
      exact .inr ⟨c, rfl, he⟩

/-! ## What a send on each bus pins down -/

/-- A request on the public value bus with slot 0 comes from the first child. -/
private theorem sent15_zero {a : Child} {b : Option Child} {air v : F} {i : Nat}
    (h : Sent (childEvents a b) 15 [0, air, ofNat i, v]) :
    (air = 0 ∧ ∃ j, ofNat j = ofNat i ∧ a.keyValues[j]? = some v) ∨
    (air = 1 ∧ ∃ j, ofNat j = ofNat i ∧ a.roots.values[j]? = some v) := by
  rcases mem_childEvents h with h | ⟨c, _, h⟩
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨ha, hj, rfl⟩ := h
      exact .inl ⟨ha, j, hj.symm, hw⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨ha, hj, rfl⟩ := h
      exact .inr ⟨ha, j, hj.symm, hw⟩
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1).elim
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1).elim
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h

/-- A request on the public value bus with slot 1 comes from the second child. -/
private theorem sent15_one {a : Child} {b : Option Child} {air v : F} {i : Nat}
    (h : Sent (childEvents a b) 15 [1, air, ofNat i, v]) :
    ∃ c, b = some c ∧
      ((air = 0 ∧ ∃ j, ofNat j = ofNat i ∧ c.keyValues[j]? = some v) ∨
       (air = 1 ∧ ∃ j, ofNat j = ofNat i ∧ c.roots.values[j]? = some v)) := by
  rcases mem_childEvents h with h | ⟨c, hb, h⟩
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1.symm).elim
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1.symm).elim
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
  · refine ⟨c, hb, ?_⟩
    rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨ha, hj, rfl⟩ := h
      exact .inl ⟨ha, j, hj.symm, hw⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨ha, hj, rfl⟩ := h
      exact .inr ⟨ha, j, hj.symm, hw⟩
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h

/-- A pre-hash request with slot 0 comes from the first child. -/
private theorem sent36_zero {a : Child} {b : Option Child} {xs : List F}
    (h : Sent (childEvents a b) 36 (0 :: xs)) : xs = a.preHash := by
  rcases mem_childEvents h with h | ⟨c, _, h⟩
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact h.1
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1).elim

/-- A pre-hash request with slot 1 comes from the second child. -/
private theorem sent36_one {a : Child} {b : Option Child} {c : Child} {xs : List F}
    (hb : b = some c) (h : Sent (childEvents a b) 36 (1 :: xs)) : xs = c.preHash := by
  rcases mem_childEvents h with h | ⟨d, hd, h⟩
  · rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp only [Prod.mk.injEq, List.cons.injEq] at h
      exact (zero_ne_one h.1.2.1.symm).elim
  · rw [hb] at hd
    cases hd
    rcases mem_events h with ⟨j, w, hw, h⟩ | ⟨j, w, hw, h⟩ | h | h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
    · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact h.1

/-! ## Reading a whole block -/

private theorem ext_of_reads {xs ys : List F} (hlen : xs.length = ys.length)
    (hs : ys.length < 2013265921)
    (h : ∀ (i : Nat) (v : F), xs[i]? = some v → ∃ j, ofNat j = ofNat i ∧ ys[j]? = some v) :
    xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs.length
  · obtain ⟨v, hv⟩ : ∃ v, xs[i]? = some v := ⟨xs[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨j, hj, hy⟩ := h i v hv
    have hjl : j < ys.length := (List.getElem?_eq_some_iff.mp hy).1
    have := ofNat_inj (by omega) (by omega) hj
    subst this
    rw [hv, hy]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Claims -/

theorem child_signed (a : Child) (b : Option Child) : Signed (childEvents a b) [15, 35, 36] [] := by
  intro e he
  rcases mem_childEvents he with h | ⟨c, _, h⟩ <;>
  rcases mem_events h with ⟨j, w, hw, rfl⟩ | ⟨j, w, hw, rfl⟩ | rfl | rfl <;>
  simp

theorem child_cache (a : Child) (b : Option Child) :
    Sent (childEvents a b) 35 ([0, 3, 0, 0] ++ a.cache) ∧
    ∀ c ∈ b, Sent (childEvents a b) 35 ([1, 3, 0, 0] ++ c.cache) := by
  refine ⟨?_, ?_⟩
  · simp [Sent, childEvents, Child.events]
  · intro c hc
    cases b with
    | none => simp at hc
    | some d =>
      cases Option.mem_some_iff.mp hc
      simp [Sent, childEvents, Child.events]

theorem child_second (a c : Child) (hc : c.Sized) :
    ∃ v, Sent (childEvents a (some c)) 15 [1, 1, 0, v] := by
  obtain ⟨-, ⟨hb, -⟩, -⟩ := hc
  obtain ⟨v, vs, hv⟩ : ∃ v vs, c.roots.values = v :: vs := by
    unfold Roots.values
    cases hr : c.roots.before with
    | nil => rw [hr] at hb; simp at hb
    | cons v vs => exact ⟨v, vs ++ c.roots.after, rfl⟩
  refine ⟨v, ?_⟩
  simp [Sent, childEvents, Child.events, pvEvents, hv, ofNat_zero]

theorem child_reads {a : Child} {b : Option Child} {es : List Event}
    (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized)
    (matchRead : ∀ bus, bus ∈ [15, 36] → ∀ msg, Received es bus msg →
      Sent (childEvents a b) bus msg) :
    RootReads es a b ∧ KeyReads es 0 a ∧ ∀ c ∈ b, KeyReads es 1 c := by
  have read15 : ∀ (slot air : F) (i : Nat) (v : F), Received es 15 [slot, air, ofNat i, v] →
      Sent (childEvents a b) 15 [slot, air, ofNat i, v] :=
    fun slot air i v h => matchRead 15 (by simp) _ h
  have read36 : ∀ (msg : List F), Received es 36 msg → Sent (childEvents a b) 36 msg :=
    fun msg h => matchRead 36 (by simp) _ h
  obtain ⟨akey, ⟨abefore, aafter⟩, -, -⟩ := ha
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- first roots
    intro xs hlen hr
    refine ext_of_reads (by simp [Roots.values, abefore, aafter, hlen]) (by simp [Roots.values, abefore, aafter]) ?_
    intro i v hv
    rcases sent15_zero (read15 0 1 i v (hr i v hv)) with ⟨h, -⟩ | ⟨-, h⟩
    · exact (zero_ne_one h.symm).elim
    · exact h
  · -- second roots
    intro xs hlen hr
    obtain ⟨v, vs, hxs⟩ : ∃ v vs, xs = v :: vs := by
      cases xs with
      | nil => simp at hlen
      | cons v vs => exact ⟨v, vs, rfl⟩
    obtain ⟨c, hbc, -⟩ := sent15_one (read15 1 1 0 v (hr 0 v (by simp [hxs])))
    refine ⟨c, hbc, ?_⟩
    have hcs : c.Sized := hb c (by simp [hbc])
    obtain ⟨-, ⟨cbefore, cafter⟩, -, -⟩ := hcs
    refine ext_of_reads (by simp [Roots.values, cbefore, cafter, hlen]) (by simp [Roots.values, cbefore, cafter]) ?_
    intro i w hw
    obtain ⟨d, hbd, h⟩ := sent15_one (read15 1 1 i w (hr i w hw))
    rw [hbc] at hbd
    cases hbd
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact (zero_ne_one h.symm).elim
    · exact h
  · -- first key
    intro xs hlen hr
    refine ext_of_reads (by simp [akey, hlen]) (by simp [akey]) ?_
    intro i v hv
    rcases sent15_zero (read15 0 0 i v (hr i v hv)) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact (zero_ne_one h).elim
  · -- first pre-hash
    intro xs hx
    exact sent36_zero (read36 _ hx)
  · -- second child
    intro c hc
    have hbc : b = some c := Option.mem_def.mp hc
    have hcs : c.Sized := hb c hc
    obtain ⟨ckey, -, -, -⟩ := hcs
    constructor
    · intro xs hlen hr
      refine ext_of_reads (by simp [ckey, hlen]) (by simp [ckey]) ?_
      intro i v hv
      obtain ⟨d, hbd, h⟩ := sent15_one (read15 1 0 i v (hr i v hv))
      rw [hbc] at hbd
      cases hbd
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact (zero_ne_one h).elim
    · intro xs hx
      exact sent36_one hbc (read36 _ hx)

end VLean.J0
