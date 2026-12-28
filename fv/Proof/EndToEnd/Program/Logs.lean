import Proof.EndToEnd.Exposure

/-! Agreement of completions and the partition induced by a permutation query. -/

set_option autoImplicit false
set_option maxRecDepth 1024
namespace VLean.EndToEnd.Exposure

theorem mem_completions {p p' : Perm} {s : Finset Block} :
    p' ∈ completions p s ↔ ∀ x ∈ s, p' x = p x := by
  classical
  simp [completions]
attribute [local irreducible] completions

theorem bad_congr {p p' : Perm} {s : Finset Block} (h : p' ∈ completions p s) :
    Bad p' s ↔ Bad p s := by
  have hd : ∀ x ∈ s, digest p' x = digest p x := by
    intro x hx
    rw [digest, digest, mem_completions.mp h x hx]
  constructor <;> rintro (⟨x, hx, hz⟩ | ⟨x, hx, y, hy, hxy, he⟩)
  · exact Or.inl ⟨x, hx, (hd x hx).symm.trans hz⟩
  · exact Or.inr ⟨x, hx, y, hy, hxy, (hd x hx).symm.trans (he.trans (hd y hy))⟩
  · exact Or.inl ⟨x, hx, (hd x hx).trans hz⟩
  · exact Or.inr ⟨x, hx, y, hy, hxy, (hd x hx).trans (he.trans (hd y hy).symm)⟩

theorem answer_eq_of_input_mem {p p' : Perm} {s : Finset Block} (r : Request)
    (h : p' ∈ completions p s) (hr : input p r ∈ s) :
    answer p' r = answer p r := by
  cases r with
  | forward x => exact mem_completions.mp h x hr
  | inverse y =>
    change p'.symm y = p.symm y
    apply p'.injective
    rw [Equiv.apply_symm_apply, mem_completions.mp h (p.symm y) hr, Equiv.apply_symm_apply]

theorem input_eq_of_answer_eq {p p' : Perm} {r : Request}
    (h : answer p' r = answer p r) : input p' r = input p r := by
  cases r
  · rfl
  · exact h

theorem input_not_mem_of_completion {p p' : Perm} {s : Finset Block} (r : Request)
    (h : p' ∈ completions p s) (hr : input p r ∉ s) : input p' r ∉ s := by
  intro hi
  have h' : p ∈ completions p' s :=
    mem_completions.mpr fun x hx => (mem_completions.mp h x hx).symm
  exact hr (input_eq_of_answer_eq (answer_eq_of_input_mem r h' hi) ▸ hi)

theorem filter_answer_eq_completions {p p' : Perm} {s : Finset Block} (r : Request)
    (h : p' ∈ completions p s) :
    ((completions p s).filter fun u => answer u r = answer p' r) =
      completions p' (insert (input p' r) s) := by
  classical
  ext u
  rw [Finset.mem_filter, mem_completions, mem_completions]
  constructor
  · rintro ⟨hu, ha⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · cases r with
      | forward x => exact ha
      | inverse y =>
        change u.symm y = p'.symm y at ha
        change u (p'.symm y) = p' (p'.symm y)
        rw [← ha, Equiv.apply_symm_apply, ha, Equiv.apply_symm_apply]
    · exact (hu x hx).trans (mem_completions.mp h x hx).symm
  · intro hu
    refine ⟨fun x hx => (hu x (Finset.mem_insert_of_mem hx)).trans
      (mem_completions.mp h x hx), ?_⟩
    exact answer_eq_of_input_mem r (mem_completions.mpr hu) (Finset.mem_insert_self _ _)

theorem card_block : Fintype.card Block = N * N := by
  have h : Fintype.card Digest = N := by
    rw [Fintype.card_congr (arrayVectorEquivFin Swirl.F 8)]
    simp only [Fintype.card_fun, Fintype.card_fin, N]
  rw [Fintype.card_prod, h]

end VLean.EndToEnd.Exposure
