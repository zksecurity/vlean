import Spec.Swirl.Expr

set_option autoImplicit false
namespace VLean.Swirl

private theorem add_val (a b : F) : (a + b).val = (a.val + b.val) % 2013265921 :=
  Fin.val_add a b

private theorem neg_val (a : F) : (-a).val = (2013265921 - a.val) % 2013265921 := by
  rw [Fin.val_neg]
  have := a.isLt
  split
  · next h =>
    have : a.val = 0 := by rw [h]; rfl
    omega
  · next h =>
    have : a.val ≠ 0 := fun z => h (Fin.ext z)
    omega

private theorem fin_add_assoc (a b c : F) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp only [add_val]
  omega

private theorem fin_neg_add_neg (a b : F) : -a + -b = -(a + b) := by
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  simp only [add_val, neg_val]
  omega

private theorem fin_add_neg (a : F) : a + -a = 0 := by
  apply Fin.ext
  have := a.isLt
  simp only [add_val, neg_val]
  change _ = 0
  omega

private theorem fin_zero_add (a : F) : (0 : F) + a = a := by
  apply Fin.ext
  have := a.isLt
  simp only [add_val]
  change (0 + a.val) % 2013265921 = a.val
  omega

private theorem fin_add_zero (a : F) : a + (0 : F) = a := by
  apply Fin.ext
  have := a.isLt
  simp only [add_val]
  change (a.val + 0) % 2013265921 = a.val
  omega

private theorem fin_neg_zero : -(0 : F) = 0 := by
  apply Fin.ext
  simp only [neg_val]
  change (2013265921 - 0) % 2013265921 = 0
  omega

private theorem fin_neg_neg (a : F) : - -a = a := by
  apply Fin.ext
  have := a.isLt
  simp only [neg_val]
  omega

theorem net_nil (k : Key) : net [] k = 0 := rfl

theorem net_cons (e : Event) (es : List Event) (k : Key) :
    net (e :: es) k = (if e.1 = k then e.2 else 0) + net es k := by
  simp [net]

theorem net_append (xs ys : List Event) (k : Key) :
    net (xs ++ ys) k = net xs k + net ys k := by
  induction xs with
  | nil => rw [List.nil_append, net_nil, fin_zero_add]
  | cons e xs ih =>
    rw [List.cons_append, net_cons, net_cons, ih, fin_add_assoc]

theorem net_single_of_ne {e : Event} {k : Key} (h : e.1 ≠ k) : net [e] k = 0 := by
  simp [net, h]

theorem net_single_self (e : Event) : net [e] e.1 = e.2 := by
  simp [net]

/-- An event with zero count contributes nothing to any key. -/
theorem net_zero_count (key k : Key) : net [(key, 0)] k = 0 := by
  by_cases h : key = k <;> simp [net, h] <;> rfl

theorem net_append_zero_count (es : List Event) (key k : Key) :
    net (es ++ [(key, 0)]) k = net es k := by
  rw [net_append, net_zero_count, fin_add_zero]

theorem net_cons_zero_count (es : List Event) (key k : Key) :
    net ((key, 0) :: es) k = net es k := by
  rw [net_cons]
  by_cases h : key = k
  · simp only [h, ite_true]; exact fin_zero_add _
  · simp only [h, ite_false]; exact fin_zero_add _

/-- A send and a receive of the same message cancel at every key. -/
theorem net_cancel_pair (key : Key) (m : F) (k : Key) :
    net [(key, m), (key, -m)] k = 0 := by
  by_cases h : key = k
  · subst h
    simp only [net_cons, net_nil, ite_true]
    rw [fin_add_zero, fin_add_neg]
  · simp only [net_cons, net_nil, h, ite_false]
    rw [fin_zero_add]; rfl

theorem Balanced.nil : Balanced [] := fun _ => rfl

theorem Balanced.append {xs ys : List Event} (hx : Balanced xs) (hy : Balanced ys) :
    Balanced (xs ++ ys) := by
  intro k
  rw [net_append, hx k, hy k]; rfl

theorem Balanced.cons_zero_count {es : List Event} (h : Balanced es) (key : Key) :
    Balanced ((key, 0) :: es) := fun k => by rw [net_cons_zero_count]; exact h k

theorem Balanced.of_cons_zero_count {es : List Event} {key : Key}
    (h : Balanced ((key, 0) :: es)) : Balanced es := fun k => by
  rw [← net_cons_zero_count es key]; exact h k

theorem Balanced.append_zero_count {es : List Event} (h : Balanced es) (key : Key) :
    Balanced (es ++ [(key, 0)]) := fun k => by rw [net_append_zero_count]; exact h k

theorem Balanced.of_append_zero_count {es : List Event} {key : Key}
    (h : Balanced (es ++ [(key, 0)])) : Balanced es := fun k => by
  rw [← net_append_zero_count es key]; exact h k

theorem Balanced.cancel_pair (key : Key) (m : F) : Balanced [(key, m), (key, -m)] :=
  net_cancel_pair key m

theorem Balanced.cons_cancel_pair {es : List Event} (h : Balanced es) (key : Key) (m : F) :
    Balanced ((key, m) :: (key, -m) :: es) :=
  Balanced.append (Balanced.cancel_pair key m) h

theorem Balanced.append_cancel_pair {es : List Event} (h : Balanced es) (key : Key) (m : F) :
    Balanced (es ++ [(key, m), (key, -m)]) :=
  Balanced.append h (Balanced.cancel_pair key m)

private theorem sum_val (xs : List F) :
    xs.sum.val = (xs.map Fin.val).sum % 2013265921 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons, add_val, ih, List.map_cons, List.sum_cons]
    omega

/-- If every event at `k` carries a count of zero or one, the sum of the counts at `k`
is the number of ones: at most the length, and positive when a one occurs. -/
private theorem unit_count (k : Key) :
    ∀ es : List Event, (∀ e ∈ es, e.1 = k → e.2 = 0 ∨ e.2 = 1) →
      (es.map fun e => if e.1 = k then e.2.val else 0).sum ≤ es.length ∧
      ((k, (1 : F)) ∈ es → 1 ≤ (es.map fun e => if e.1 = k then e.2.val else 0).sum)
  | [], _ => ⟨by simp, by simp⟩
  | e :: es, h => by
    have ih := unit_count k es fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · by_cases ek : e.1 = k
      · rcases he ek with z | o
        · simp [ek, z]; omega
        · simp [ek, o]; omega
      · simp [ek]; omega
    · rintro (hm | hm)
      · have ek : e.1 = k := by rw [← hm]
        have : e.2 = 1 := by rw [← hm]
        simp [ek, this]
      · have := ih.2 hm
        omega

theorem Balanced.match_send {es : List Event} {k : Key} (h : Balanced es)
    (small : es.length < 2013265921) (sent : (k, (1 : F)) ∈ es) :
    ∃ m : F, (k, m) ∈ es ∧ m ≠ 0 ∧ m ≠ 1 := by
  refine Classical.byContradiction fun none => ?_
  have only : ∀ e ∈ es, e.1 = k → e.2 = 0 ∨ e.2 = 1 := by
    intro e he ek
    refine Classical.byContradiction fun c => ?_
    exact none ⟨e.2, by rw [← ek]; exact he, fun z => c (.inl z), fun o => c (.inr o)⟩
  have u := unit_count k es only
  have hn := congrArg Fin.val (h k)
  have eq : (net es k).val =
      (es.map fun e => if e.1 = k then e.2.val else 0).sum % 2013265921 := by
    unfold net
    rw [sum_val, List.map_map]
    congr 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp]
    split <;> rfl
  rw [eq] at hn
  have := u.2 sent
  have := u.1
  change _ % 2013265921 = 0 at hn
  omega

private theorem net_neg_events (es : List Event) (k : Key) :
    net (es.map fun e => (e.1, -e.2)) k = -net es k := by
  induction es with
  | nil => exact fin_neg_zero.symm
  | cons e es ih =>
    rw [List.map_cons, net_cons, net_cons, ih, ← fin_neg_add_neg]
    by_cases ek : e.1 = k
    · simp [ek]
    · simp only [ek, ite_false]; rw [fin_neg_zero]

theorem Balanced.match_receive {es : List Event} {k : Key} (h : Balanced es)
    (small : es.length < 2013265921) (sent : (k, (-1 : F)) ∈ es) :
    ∃ m : F, (k, m) ∈ es ∧ m ≠ 0 ∧ m ≠ -1 := by
  have hb : Balanced (es.map fun e => (e.1, -e.2)) := fun j => by
    rw [net_neg_events, h j]; exact fin_neg_zero
  have one : (k, (1 : F)) ∈ es.map fun e => (e.1, -e.2) :=
    List.mem_map.mpr ⟨(k, -1), sent, by
      show (k, -(-1 : F)) = (k, 1)
      rw [fin_neg_neg]⟩
  obtain ⟨m, hm, m0, m1⟩ := hb.match_send (by simpa using small) one
  obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
  have hk : e.1 = k := congrArg Prod.fst ee
  have hv : -e.2 = m := congrArg Prod.snd ee
  refine ⟨e.2, ?_, ?_, ?_⟩
  · rw [← hk]; exact he
  · intro z; apply m0; rw [← hv, z]; exact fin_neg_zero
  · intro z; apply m1; rw [← hv, z]; exact fin_neg_neg 1 ▸ rfl

end VLean.Swirl
