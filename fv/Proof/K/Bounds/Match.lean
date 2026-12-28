import Proof.Swirl.Balance

set_option autoImplicit false
namespace VLean.Swirl

/-- At a key with only zero and unit contributions, the net is the number of
unit contributions, reduced in the field. -/
private theorem unit_net (key : Key) (events : List Event)
    (unit : ∀ e ∈ events, e.1 = key → e.2 = 0 ∨ e.2 = 1) :
    ∃ n : Nat, n ≤ events.length ∧ (net events key).val = n % 2013265921 ∧
      ((key, (1 : F)) ∈ events → 0 < n) := by
  induction events with
  | nil => exact ⟨0, by simp, rfl, by simp⟩
  | cons e events ih =>
    obtain ⟨n, hn, hval, hpos⟩ := ih (fun x hx => unit x (List.mem_cons_of_mem _ hx))
    have step {b : F} (h : (if e.1 = key then e.2 else 0) = b) :
        (net (e :: events) key).val = (b.val + n) % 2013265921 := by
      rw [net_cons, h, Fin.val_add, hval]
      omega
    have zero (h : (if e.1 = key then e.2 else 0) = 0) (hne : e ≠ (key, (1 : F))) :
        ∃ m : Nat, m ≤ (e :: events).length ∧
          (net (e :: events) key).val = m % 2013265921 ∧
          ((key, (1 : F)) ∈ e :: events → 0 < m) := by
      refine ⟨n, by simp; omega, by simpa using step h, ?_⟩
      intro hm
      exact hpos ((List.mem_cons.mp hm).resolve_left (Ne.symm hne))
    by_cases hk : e.1 = key
    · rcases unit e List.mem_cons_self hk with h0 | h1
      · exact zero (by simp [hk, h0]) (by
          intro he
          have : e.2 = (1 : F) := congrArg Prod.snd he
          rw [h0] at this
          contradiction)
      · refine ⟨n + 1, by simp; omega, ?_, by omega⟩
        rw [step (b := 1) (by simp [hk, h1])]
        change (1 + n) % 2013265921 = (n + 1) % 2013265921
        rw [Nat.add_comm 1]
    · exact zero (by simp [hk]) (fun he => hk (congrArg Prod.fst he))

private theorem net_eq_zero_of_no_match (key : Key) (events : List Event)
    (zero : ∀ m : F, (key, m) ∈ events → m = 0) : net events key = 0 := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    rw [net_cons, ih (fun m hm => zero m (List.mem_cons_of_mem _ hm))]
    have h : (if e.1 = key then e.2 else 0) = 0 := by
      split
      · next hk =>
        exact zero e.2 (List.mem_cons.mpr (.inl (Prod.ext hk.symm rfl)))
      · rfl
    rw [h]
    rfl

/-- A unit send in a small request list requires a nonzero provider at its key.
Only request contributions at that key must be zero or one. The provider
suffix may have any length and arbitrary counts. -/
theorem Balanced.match_send_suffix {requests providers : List Event} {key : Key}
    (balanced : Balanced (requests ++ providers)) (small : requests.length < 2013265921)
    (sent : (key, (1 : F)) ∈ requests)
    (unit : ∀ e ∈ requests, e.1 = key → e.2 = 0 ∨ e.2 = 1) :
    ∃ m : F, (key, m) ∈ providers ∧ m ≠ 0 := by
  refine Classical.byContradiction fun absent => ?_
  have hp := net_eq_zero_of_no_match key providers (fun m hm => by
    refine Classical.byContradiction fun hn => ?_
    exact absent ⟨m, hm, hn⟩)
  obtain ⟨n, hn, hval, hpos⟩ := unit_net key requests unit
  have hnet := congrArg Fin.val (balanced key)
  rw [net_append, hp, Fin.val_add, hval] at hnet
  change (n % 2013265921 + 0) % 2013265921 = 0 at hnet
  have := hpos sent
  omega

end VLean.Swirl
