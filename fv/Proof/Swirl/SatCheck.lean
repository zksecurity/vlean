/-
A Boolean certificate for `Sat` on concrete witnesses, meant for `decide +kernel`.
The check drops events with count zero, then cancels the counts one key at a time.
-/
import Proof.Swirl.Balance

set_option autoImplicit false
namespace VLean.Swirl

/-- The counts at each key sum to zero, checked one key at a time. The fuel bounds
the number of distinct keys; running out fails. -/
def cancels : Nat → List Event → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, e :: es =>
    match es.partition (fun d => decide (d.1 = e.1)) with
    | (same, rest) => decide (e.2 + (same.map Prod.snd).sum = 0) && cancels n rest

def balancedCheck (es : List Event) : Bool :=
  let live := es.filter (fun e => !decide (e.2 = 0))
  cancels live.length live

def satCheck (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (boundary : List Event) : Bool :=
  match evaluate c params pvs heights witness with
  | some events => balancedCheck (events ++ boundary)
  | none => false

private theorem net_filter (p : Event → Bool) (es : List Event) (k : Key) :
    net es k = net (es.filter p) k + net (es.filter (fun e => !p e)) k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [net_cons, ih]
    cases hp : p e
    · simp only [List.filter_cons, hp, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        net_cons]
      grind
    · simp only [List.filter_cons, hp, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        net_cons]
      grind

private theorem net_same (x : Key) (es : List Event) (hs : ∀ d ∈ es, d.1 = x) (k : Key) :
    net es k = if x = k then (es.map Prod.snd).sum else 0 := by
  induction es with
  | nil => simp [net_nil]
  | cons e es ih =>
    rw [net_cons, ih fun d hd => hs d (List.mem_cons_of_mem _ hd)]
    have he : e.1 = x := hs e List.mem_cons_self
    by_cases h : x = k
    · simp [he, h]
    · simp [he, h]

private theorem net_live (es : List Event) (k : Key) :
    net (es.filter (fun e => !decide (e.2 = 0))) k = net es k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.2 = 0
    · simp only [List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih, net_cons, h]
      simp
    · simp only [List.filter_cons, h, decide_false, Bool.not_false, ite_true]
      rw [net_cons, net_cons, ih]

theorem cancels_sound : ∀ (n : Nat) (es : List Event), cancels n es = true → Balanced es
  | _, [], _ => Balanced.nil
  | 0, _ :: _, h => by simp [cancels] at h
  | n + 1, e :: es, h => by
    simp only [cancels, List.partition_eq_filter_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsum, hrest⟩ := h
    have ih := cancels_sound n _ hrest
    intro k
    rw [net_cons, net_filter (fun d => decide (d.1 = e.1)) es k,
      net_same e.1 _ (fun d hd => by simpa using (List.mem_filter.mp hd).2) k]
    have hr := ih k
    simp only [Function.comp_def] at hr ⊢
    rw [hr]
    by_cases hk : e.1 = k
    · simp only [hk, ite_true, Fin.add_zero]
      rw [← hk]; exact hsum
    · simp [hk]

theorem balancedCheck_sound {es : List Event} (h : balancedCheck es = true) : Balanced es :=
  fun k => by
    rw [← net_live]
    exact cancels_sound _ _ h k

theorem sat_of_check {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {boundary : List Event}
    (h : satCheck c params pvs heights witness boundary = true) :
    Sat c params pvs heights witness boundary := by
  unfold satCheck at h
  split at h
  · next events he => exact ⟨events, he, balancedCheck_sound h⟩
  · simp at h

end VLean.Swirl
