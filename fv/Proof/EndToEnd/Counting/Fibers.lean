import Proof.EndToEnd.Exposure

set_option autoImplicit false
namespace VLean.EndToEnd.Exposure

open scoped BigOperators

theorem mem_completions_iff {p q : Perm} {s : Finset Block} :
    q ∈ completions p s ↔ ∀ x ∈ s, q x = p x := by
  classical
  simp [completions]

theorem mem_completions_symm {p q : Perm} {s : Finset Block} :
    q ∈ completions p s ↔ q.symm ∈ completions p.symm (s.map p.toEmbedding) := by
  rw [mem_completions_iff, mem_completions_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change q.symm (p x) = p.symm (p x)
    calc
      q.symm (p x) = x := by rw [← h x hx, Equiv.symm_apply_apply]
      _ = p.symm (p x) := (p.symm_apply_apply x).symm
  · intro h x hx
    have h' := h (p x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [Equiv.symm_apply_apply] at h'
    calc
      q x = q (q.symm (p x)) := congrArg q h'.symm
      _ = p x := q.apply_symm_apply (p x)

section

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {p : Equiv.Perm α} {s : Finset α} {perms : Finset (Equiv.Perm α)}
variable (agree : ∀ q : Equiv.Perm α, q ∈ perms ↔ ∀ z ∈ s, q z = p z)
include agree

private theorem eval_mem_unused {q : Equiv.Perm α} {x : α}
    (hx : x ∉ s) (hq : q ∈ perms) :
    q x ∈ Finset.univ \ s.map p.toEmbedding := by
  classical
  refine (Finset.mem_sdiff (s := Finset.univ) (t := s.map p.toEmbedding) (a := q x)).mpr
    ⟨Finset.mem_univ _, ?_⟩
  intro h
  obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h
  change p z = q x at heq
  rw [← (agree q).mp hq z hz] at heq
  exact hx (q.injective heq ▸ hz)

omit [Fintype α] in
open scoped Classical in
/-- Swapping two unused outputs is a bijection of their answer fibers. -/
private theorem card_eval_fiber_eq (x : α)
    {a b : α} (ha : a ∉ s.map p.toEmbedding) (hb : b ∉ s.map p.toEmbedding) :
    (perms.filter fun q => q x = a).card =
      (perms.filter fun q => q x = b).card := by
  classical
  let swap := Equiv.swap a b
  have preserve (q : Equiv.Perm α) (hq : q ∈ perms) :
      q.trans swap ∈ perms := by
    refine (agree (q.trans swap)).mpr fun z hz => ?_
    have hm : p z ∈ s.map p.toEmbedding := Finset.mem_map.mpr ⟨z, hz, rfl⟩
    change swap (q z) = p z
    rw [(agree q).mp hq z hz]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => ha (h ▸ hm)) (fun h => hb (h ▸ hm))
  have involutive : Function.Involutive (fun q : Equiv.Perm α => q.trans swap) := by
    intro q
    apply Equiv.ext
    intro z
    change swap (swap (q z)) = q z
    exact Equiv.swap_apply_self a b (q z)
  let fiber (y : α) := perms.filter fun q => q x = y
  change (fiber a).card = (fiber b).card
  refine Finset.card_bij' (fun q _ => q.trans swap) (fun q _ => q.trans swap)
    ?_ ?_ (fun q _ => involutive q) (fun q _ => involutive q)
  · intro q hq
    have ⟨hc, h⟩ : q ∈ perms ∧ q x = a := Finset.mem_filter.mp hq
    change q.trans swap ∈ perms.filter (fun q => q x = b)
    rw [Finset.mem_filter]
    refine ⟨preserve q hc, ?_⟩
    change swap (q x) = b
    rw [h, Equiv.swap_apply_left]
  · intro q hq
    have ⟨hc, h⟩ : q ∈ perms ∧ q x = b := Finset.mem_filter.mp hq
    change q.trans swap ∈ perms.filter (fun q => q x = a)
    rw [Finset.mem_filter]
    refine ⟨preserve q hc, ?_⟩
    change swap (q x) = a
    rw [h, Equiv.swap_apply_right]

open scoped Classical in
/-- The fraction of completions satisfying a forward answer predicate is the
fraction of unused answers satisfying it, expressed without division. -/
private theorem card_filter_eval_mul_of_agrees (x : α) (hx : x ∉ s)
    (test : α → Prop) [DecidablePred test] :
    (perms.filter fun q => test (q x)).card *
        (Fintype.card α - s.card) =
      perms.card *
        ((Finset.univ \ s.map p.toEmbedding).filter test).card := by
  classical
  let unused := Finset.univ \ s.map p.toEmbedding
  let hits := unused.filter test
  let fiber (y : α) := (perms.filter fun q => q x = y).card
  have hp : p ∈ perms := (agree p).mpr fun _ _ => rfl
  have hpx : p x ∈ unused := eval_mem_unused agree hx hp
  have hfiber (y : α) (hy : y ∈ unused) : fiber y = fiber (p x) :=
    card_eval_fiber_eq agree x (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hpx).2
  have htotal : perms.card = unused.card * fiber (p x) := calc
    _ = ∑ y ∈ unused, fiber y :=
      Finset.card_eq_sum_card_fiberwise (fun _ hq => eval_mem_unused agree hx hq)
    _ = _ := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Nat.nsmul_eq_mul]
  have hhit : (perms.filter fun q => test (q x)).card =
      hits.card * fiber (p x) := calc
    _ = ∑ y ∈ hits, fiber y := by
      rw [Finset.sum_card_fiberwise_eq_card_filter perms hits (fun q => q x)]
      congr 1
      ext q
      simp only [Finset.mem_filter, hits]
      exact and_congr_right (fun hq => (and_iff_right (eval_mem_unused agree hx hq)).symm)
    _ = _ := by
      rw [Finset.sum_congr rfl (fun y hy => hfiber y (Finset.mem_filter.mp hy).1),
        Finset.sum_const, Nat.nsmul_eq_mul]
  have hunused : unused.card = Fintype.card α - s.card := by
    rw [show unused = Finset.univ \ s.map p.toEmbedding from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map]
  change _ * _ = _ * hits.card
  rw [← hunused, htotal, hhit]
  ac_rfl

end

open scoped Classical in
/-- Count completions satisfying a forward answer predicate by counting
unused answers satisfying that predicate. -/
theorem card_filter_eval_mul (p : Perm) (s : Finset Block) (x : Block) (hx : x ∉ s)
    (test : Block → Prop) [DecidablePred test] :
    ((completions p s).filter fun q => test (q x)).card *
        (Fintype.card Block - s.card) =
      (completions p s).card *
        ((Finset.univ \ s.map p.toEmbedding).filter test).card :=
  card_filter_eval_mul_of_agrees (p := p) (s := s) (perms := completions p s)
    (fun q => mem_completions_iff (p := p) (q := q) (s := s)) x hx test

end VLean.EndToEnd.Exposure
