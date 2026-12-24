import Proof.EndToEnd.Counting.Fibers

set_option autoImplicit false
namespace VLean.EndToEnd.Exposure

open scoped BigOperators

-- Keep elaboration from reducing the permutation and block enumerations.
attribute [local irreducible] completions Finset.univ

private theorem card_vector (α : Type) [Fintype α] (n : Nat) :
    Fintype.card (Vector α n) = Fintype.card α ^ n := calc
  _ = Fintype.card (Fin n → α) := Fintype.card_congr (arrayVectorEquivFin α n)
  _ = Fintype.card α ^ Fintype.card (Fin n) := Fintype.card_fun
  _ = _ := congrArg (fun m => Fintype.card α ^ m) (Fintype.card_fin n)

private theorem card_digest : Fintype.card Digest = N :=
  (card_vector Swirl.F 8).trans (congrArg (· ^ 8) (Fintype.card_fin 2013265921))

attribute [local irreducible] Fintype.card N

private theorem card_square (α : Type) [Fintype α] (n : Nat) (h : Fintype.card α = n) :
    Fintype.card (α × α) = n * n := calc
  _ = Fintype.card α * Fintype.card α := Fintype.card_prod α α
  _ = _ := congrArg₂ Nat.mul h h

private theorem card_block : Fintype.card Block = N * N :=
  card_square Digest N card_digest

private theorem card_fiber_le {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (answers : Finset (α × α)) (d : β) :
    (answers.filter fun y => f y.1 = d).card ≤ Fintype.card α := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb hright
  have ha' : f a.1 = d := (Finset.mem_filter.mp ha).2
  have hb' : f b.1 = d := (Finset.mem_filter.mp hb).2
  exact Prod.ext (hf (ha'.trans hb'.symm)) hright

/-- With one side fixed, the feed-forward value is injective in the first
half of the answer. Projecting each fiber to the second half bounds its size. -/
private theorem card_digest_fiber_le (x : Block) (answers : Finset Block) (d : Digest) :
    (answers.filter fun y => Vector.zipWith (· + ·) y.1 x.1 = d).card ≤ N := by
  have hinj : Function.Injective (fun y : Digest => Vector.zipWith (· + ·) y x.1) := by
    intro a b hab
    apply Vector.ext
    intro i hi
    have h := congrArg (fun v : Digest => v[i]) hab
    simp only [Vector.getElem_zipWith] at h
    exact add_right_cancel h
  exact (card_fiber_le _ hinj answers d).trans_eq card_digest

open scoped Classical in
private theorem card_digest_hits_le (x : Block) (answers : Finset Block)
    (targets : Finset Digest) :
    (answers.filter fun y => Vector.zipWith (· + ·) y.1 x.1 ∈ targets).card ≤
      targets.card * N := by
  let value (y : Block) : Digest := Vector.zipWith (· + ·) y.1 x.1
  calc
    _ = ∑ d ∈ targets, (answers.filter fun y => value y = d).card :=
      (Finset.sum_card_fiberwise_eq_card_filter answers targets value).symm
    _ ≤ ∑ _ ∈ targets, N :=
      Finset.sum_le_sum (fun d _ => card_digest_fiber_le x answers d)
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]

open scoped Classical in
private theorem forward_hits_bound (p : Perm) (s : Finset Block) (x : Block)
    (hx : x ∉ s) (targets : Finset Digest) :
    ((completions p s).filter fun q => digest q x ∈ targets).card * (N * N - s.card) ≤
      (completions p s).card * (targets.card * N) := calc
  _ = ((completions p s).filter fun q => digest q x ∈ targets).card *
        (Fintype.card Block - s.card) :=
    congrArg (fun n => _ * (n - s.card)) card_block.symm
  _ = ((completions p s).filter
        fun q => Vector.zipWith (· + ·) (q x).1 x.1 ∈ targets).card *
        (Fintype.card Block - s.card) :=
    congrArg (fun qs : Finset Perm => qs.card * (Fintype.card Block - s.card))
      (Finset.filter_congr (fun _ _ => by simp only [digest]))
  _ = (completions p s).card *
      ((Finset.univ \ s.map p.toEmbedding).filter
        fun y => Vector.zipWith (· + ·) y.1 x.1 ∈ targets).card :=
    card_filter_eval_mul p s x hx (fun y => Vector.zipWith (· + ·) y.1 x.1 ∈ targets)
  _ ≤ _ := Nat.mul_le_mul_left _ (card_digest_hits_le x _ targets)

open scoped Classical in
private noncomputable def badTargets (p : Perm) (s : Finset Block) : Finset Digest :=
  insert zero (s.image (digest p))

private theorem card_badTargets_le (p : Perm) (s : Finset Block) :
    (badTargets p s).card ≤ s.card + 1 := by
  classical
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private theorem fresh_digest_hits {p q : Perm} {s : Finset Block} {x : Block}
    (hgood : ¬ Bad p s) (hq : q ∈ completions p s) (hbad : Bad q (insert x s)) :
    digest q x ∈ badTargets p s := by
  classical
  have hagree (z : Block) (hz : z ∈ s) : digest q z = digest p z := by
    unfold digest
    rw [mem_completions_iff.mp hq z hz]
  have zero_mem : zero ∈ badTargets p s := Finset.mem_insert_self _ _
  have seen_mem (z : Block) (hz : z ∈ s) : digest q z ∈ badTargets p s := by
    rw [hagree z hz]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (digest p) hz)
  rcases hbad with ⟨z, hz, hzero⟩ | ⟨z, hz, w, hw, hne, heq⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hzero ▸ zero_mem
    · exact (hgood (Or.inl ⟨z, hz, (hagree z hz).symm.trans hzero⟩)).elim
  · rcases Finset.mem_insert.mp hz with rfl | hzSeen
    · rcases Finset.mem_insert.mp hw with rfl | hwSeen
      · exact (hne rfl).elim
      · rw [heq]
        exact seen_mem w hwSeen
    · rcases Finset.mem_insert.mp hw with rfl | hwSeen
      · rw [← heq]
        exact seen_mem z hzSeen
      · exact (hgood (Or.inr ⟨z, hzSeen, w, hwSeen, hne,
          (hagree z hzSeen).symm.trans (heq.trans (hagree w hwSeen))⟩)).elim

private theorem digest_symm (q : Perm) (y : Block) :
    digest q.symm y = digest q (q.symm y) := by
  unfold digest
  rw [Equiv.apply_symm_apply]
  exact Vector.zipWith_comm_of_comm (fun a b : Swirl.F => add_comm a b)

/-- A fresh query in either direction can hit only zero or a previously
recorded digest, with at most `N` unused answers per target. -/
theorem stepBound : StepBound := by
  classical
  intro p s r hgood hfresh
  let targets := badTargets p s
  have htargets : targets.card ≤ s.card + 1 := card_badTargets_le p s
  cases r with
  | forward x =>
    change x ∉ s at hfresh
    have hfilter :
        ((completions p s).filter fun q => Bad q (insert x s)).card ≤
          ((completions p s).filter fun q => digest q x ∈ targets).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hc, fresh_digest_hits hgood hc hb⟩
    exact (Nat.mul_le_mul_right _ hfilter).trans
      ((forward_hits_bound p s x hfresh targets).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N htargets)))
  | inverse y =>
    let observed := s.map p.toEmbedding
    change p.symm y ∉ s at hfresh
    have hy : y ∉ observed := by
      intro h
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp h
      change p x = y at hxy
      exact hfresh (by rw [← hxy, Equiv.symm_apply_apply]; exact hx)
    have hfilter :
        ((completions p s).filter fun q => Bad q (insert (q.symm y) s)).card ≤
          ((completions p.symm observed).filter fun q => digest q y ∈ targets).card := by
      refine Finset.card_le_card_of_injOn (fun q : Perm => q.symm) ?_
        Equiv.symm_bijective.injective.injOn
      intro q hq
      obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨mem_completions_symm.mp hc, ?_⟩
      rw [digest_symm]
      exact fresh_digest_hits hgood hc hb
    have hc : (completions p s).card = (completions p.symm observed).card :=
      Finset.card_equiv (Equiv.symmEquiv Block Block) (fun _ => mem_completions_symm)
    have hobs : observed.card = s.card := Finset.card_map _
    have hbound := forward_hits_bound p.symm observed y hy targets
    rw [hobs, ← hc] at hbound
    exact (Nat.mul_le_mul_right _ hfilter).trans
      (hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N htargets)))

end VLean.EndToEnd.Exposure
