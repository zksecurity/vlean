import Proof.J0.Claims
import Proof.J0.Bounds
import Proof.Swirl.Balance

/-!
The second copy of the public values that AIR 20 sends is cancelled by its reads. A read of a
public value can only be matched by the verifier's request, so an accepted evaluation with these
extra events is an accepted evaluation without them, together with the statement that the
evaluator read the child's own values.
-/

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-! ## Events of the children -/

private theorem ofNat_val' (i : Nat) (h : i < 2013265921) : (ofNat i).val = i := by
  simp [ofNat, Fin.ofNat, Nat.mod_eq_of_lt h]

private theorem ofNat_inj' {i j : Nat} (hi : i < 2013265921) (hj : j < 2013265921)
    (h : ofNat i = ofNat j) : i = j := by
  have := congrArg Fin.val h
  rwa [ofNat_val' i hi, ofNat_val' j hj] at this

private theorem zero_ne_one' : (0 : F) ≠ 1 := by decide

/-- Every request of a child has count one. -/
private theorem child_count {a : Child} {b : Option Child} {e : Event}
    (h : e ∈ childEvents a b) : e.2 = 1 := by
  rcases mem_childEvents h with h | ⟨c, _, h⟩ <;>
  rcases mem_events h with ⟨j, w, hw, rfl⟩ | ⟨j, w, hw, rfl⟩ | rfl | rfl <;> rfl

/-- A public value request of a child names its slot, its block and its position. -/
private theorem mem_pv {a : Child} {b : Option Child} (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized)
    {i air j v : F} (h : ((15, [i, air, j, v]), 1) ∈ childEvents a b) :
    ∃ (c : Child) (n : Nat), c.Sized ∧ (i = 0 ∧ c = a ∨ i = 1 ∧ b = some c) ∧ j = ofNat n ∧
      ((air = 0 ∧ c.keyValues[n]? = some v) ∨ (air = 1 ∧ c.roots.values[n]? = some v)) := by
  rcases mem_childEvents h with h | ⟨c, hbc, h⟩
  · rcases mem_events h with ⟨n, w, hw, h⟩ | ⟨n, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨hi, hair, hj, rfl⟩ := h
      exact ⟨a, n, ha, .inl ⟨hi, rfl⟩, hj, .inl ⟨hair, hw⟩⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨hi, hair, hj, rfl⟩ := h
      exact ⟨a, n, ha, .inl ⟨hi, rfl⟩, hj, .inr ⟨hair, hw⟩⟩
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h
  · have hcs : c.Sized := hb c (by simp [hbc])
    rcases mem_events h with ⟨n, w, hw, h⟩ | ⟨n, w, hw, h⟩ | h | h
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨hi, hair, hj, rfl⟩ := h
      exact ⟨c, n, hcs, .inr ⟨hi, hbc⟩, hj, .inl ⟨hair, hw⟩⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      obtain ⟨hi, hair, hj, rfl⟩ := h
      exact ⟨c, n, hcs, .inr ⟨hi, hbc⟩, hj, .inr ⟨hair, hw⟩⟩
    · simp [Prod.mk.injEq] at h
    · simp [Prod.mk.injEq] at h

/-- A position of a public value block is read at most once among the children. -/
private theorem pv_unique {a : Child} {b : Option Child} (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized)
    {i air j v w : F} (h1 : ((15, [i, air, j, v]), 1) ∈ childEvents a b)
    (h2 : ((15, [i, air, j, w]), 1) ∈ childEvents a b) : v = w := by
  obtain ⟨c, n, hcs, hc, rfl, hv⟩ := mem_pv ha hb h1
  obtain ⟨d, m, hds, hd, hnm, hw⟩ := mem_pv ha hb h2
  have hcd : d = c := by
    rcases hc with ⟨hi, rfl⟩ | ⟨hi, hbc⟩ <;> rcases hd with ⟨hi', rfl⟩ | ⟨hi', hbd⟩
    · rfl
    · exact absurd (hi.symm.trans hi') zero_ne_one'
    · exact absurd (hi'.symm.trans hi) zero_ne_one'
    · rw [hbc] at hbd
      exact (Option.some.inj hbd).symm
  subst hcd
  obtain ⟨hkey, ⟨hbefore, hafter⟩, -, -⟩ := hds
  have hroots : d.roots.values.length = 16 := by simp [Roots.values, hbefore, hafter]
  rcases hv with ⟨hair, hv⟩ | ⟨hair, hv⟩ <;> rcases hw with ⟨hair', hw⟩ | ⟨hair', hw⟩
  · have hn := (List.getElem?_eq_some_iff.mp hv).1
    have hm := (List.getElem?_eq_some_iff.mp hw).1
    have := ofNat_inj' (by omega) (by omega) hnm
    subst this
    rw [hv] at hw
    exact Option.some.inj hw
  · exact absurd (hair.symm.trans hair') zero_ne_one'
  · exact absurd (hair'.symm.trans hair) zero_ne_one'
  · have hn := (List.getElem?_eq_some_iff.mp hv).1
    have hm := (List.getElem?_eq_some_iff.mp hw).1
    have := ofNat_inj' (by omega) (by omega) hnm
    subst this
    rw [hv] at hw
    exact Option.some.inj hw

/-! ## The evaluator events -/

private def step (read : F → F → F → F) (e : Event) : List Event :=
  match e.1 with
  | (15, [i, air, j, _]) => [e, ((15, [i, air, j, read i air j]), -1)]
  | _ => []

private theorem evaluatorEvents_eq (a : Child) (b : Option Child) (read : F → F → F → F) :
    evaluatorEvents a b read = (childEvents a b).flatMap (step read) := rfl

private theorem step_length (read : F → F → F → F) (e : Event) : (step read e).length ≤ 2 := by
  unfold step
  split <;> simp

private theorem flatMap_length_le (read : F → F → F → F) :
    ∀ l : List Event, (l.flatMap (step read)).length ≤ 2 * l.length
  | [] => by simp
  | e :: l => by
    have := step_length read e
    have := flatMap_length_le read l
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem mem_step {read : F → F → F → F} {e x : Event} (h : x ∈ step read e) :
    x = e ∨ x.2 = -1 := by
  unfold step at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · simp at h

private theorem balanced_step {read : F → F → F → F} :
    ∀ l : List Event, (∀ e ∈ l, e.2 = 1) →
      (∀ i air j v, ((15, [i, air, j, v]), 1) ∈ l → read i air j = v) →
      Balanced (l.flatMap (step read))
  | [], _, _ => Balanced.nil
  | e :: l, hc, hr => by
    rw [List.flatMap_cons]
    refine Balanced.append ?_ (balanced_step l (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun i air j v hm => hr i air j v (List.mem_cons_of_mem _ hm)))
    obtain ⟨⟨bus, msg⟩, c⟩ := e
    have hcount : c = 1 := hc _ List.mem_cons_self
    subst hcount
    unfold step
    split
    · next _ i air j x heq =>
      have heq' : (bus, msg) = (15, [i, air, j, x]) := heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      have hx : read i air j = x := hr i air j x List.mem_cons_self
      rw [hx]
      exact Balanced.cancel_pair (15, [i, air, j, x]) 1
    · exact Balanced.nil

/-! ## Normalization -/

private theorem add_zero_F (x : F) : x + 0 = x := by
  apply Fin.ext
  have := x.isLt
  rw [Fin.val_add]
  change (x.val + 0) % 2013265921 = x.val
  omega

private theorem balanced_of_append {xs ys : List Event} (hy : Balanced ys)
    (h : Balanced (xs ++ ys)) : Balanced xs := fun k => by
  have := h k
  rwa [net_append, hy k, add_zero_F] at this

/-- The count of events is below the characteristic, even with the evaluator's copies. -/
private theorem count_bound {s : Setup} {p : Pins} {a : Child} {b : Option Child} {out : Roots}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock events : List Event}
    (read : F → F → F → F)
    (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized) (hs : stock.length ≤ 1024 * 2 ^ 19)
    (ev : evaluate Generated.circuit s.params (publicValues p out) heights witness =
      some events) :
    (events ++ ((childEvents a b ++ stock) ++ evaluatorEvents a b read)).length < 2013265921 := by
  have h1 := evaluate_length Generated.circuit s.params (publicValues p out) heights witness
    events ev
  have hmax : Generated.circuit.maxLog = 19 := rfl
  have hsum : (Generated.circuit.airs.map (·.interactions.length)).sum = 137 := by decide
  rw [hmax, hsum] at h1
  have h2 := childEvents_length_le a b ha hb
  have h3 := flatMap_length_le read (childEvents a b)
  rw [← evaluatorEvents_eq] at h3
  simp only [List.length_append]
  omega

theorem normalize_pvs (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (read : F → F → F → F)
    (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized)
    (limit : stock.length ≤ 1024 * 2 ^ 19) (hs : ∀ e ∈ stock, StockEvent log e)
    (localReads : ∀ events, evaluate Generated.circuit s.params (publicValues p out) heights
      witness = some events → ∀ e ∈ events, e.1.1 = 15 → e.2 = 0 ∨ e.2 = -1) :
    Sat Generated.circuit s.params (publicValues p out) heights witness
        ((childEvents a b ++ stock) ++ evaluatorEvents a b read) ↔
      Sat Generated.circuit s.params (publicValues p out) heights witness
        (childEvents a b ++ stock) ∧
      ∀ i air j v, ((15, [i, air, j, v]), 1) ∈ childEvents a b → read i air j = v := by
  constructor
  · rintro ⟨events, ev, hbal⟩
    have hread : ∀ i air j v, ((15, [i, air, j, v]), 1) ∈ childEvents a b →
        read i air j = v := by
      intro i air j v hv
      have small := count_bound (s := s) (p := p) (out := out) (heights := heights)
        (witness := witness) read ha hb limit ev
      have hrecv : (((15, [i, air, j, read i air j]), (-1 : F)) ∈
          events ++ ((childEvents a b ++ stock) ++ evaluatorEvents a b read)) := by
        simp only [List.mem_append]
        refine .inr (.inr ?_)
        rw [evaluatorEvents_eq, List.mem_flatMap]
        exact ⟨_, hv, by simp [step]⟩
      obtain ⟨m, hm, m0, m1⟩ := hbal.match_receive small hrecv
      have hmC : ((15, [i, air, j, read i air j]), m) ∈ childEvents a b := by
        rcases List.mem_append.mp hm with hm | hm
        · exact absurd (localReads events ev _ hm rfl) (by rintro (h | h) <;> contradiction)
        · rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact hm
            · exfalso
              rcases hs _ hm with ⟨-, h⟩ | ⟨c, -, -, -, -, h⟩ <;> simp at h
          · rw [evaluatorEvents_eq, List.mem_flatMap] at hm
            obtain ⟨e, he, hx⟩ := hm
            rcases mem_step hx with rfl | h
            · exact he
            · exact absurd h m1
      have := child_count hmC
      simp only at this
      subst this
      exact pv_unique ha hb hmC hv
    have hE : Balanced (evaluatorEvents a b read) :=
      balanced_step _ (fun e he => child_count he) hread
    exact ⟨⟨events, ev, balanced_of_append hE (by rwa [← List.append_assoc] at hbal)⟩, hread⟩
  · rintro ⟨⟨events, ev, hbal⟩, hread⟩
    have hE : Balanced (evaluatorEvents a b read) :=
      balanced_step _ (fun e he => child_count he) hread
    refine ⟨events, ev, ?_⟩
    rw [← List.append_assoc]
    exact hbal.append hE

end VLean.J0
