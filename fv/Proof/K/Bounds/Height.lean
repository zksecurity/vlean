import Proof.Swirl.Tables

set_option autoImplicit false
namespace VLean.Swirl

/-- Each modeled AIR is at its VK index and its coefficient covers every
interaction slot. The limit can also have coefficients for unmodeled AIRs. -/
def HeightLimit.covers (limit : HeightLimit) (airs : List Air) : Bool :=
  airs.zipIdx.all fun (air, i) =>
    air.id == i && match limit.coefficients[i]? with
      | none => false
      | some weight => air.interactions.length ≤ weight

/-- The height charge in VK order, including AIRs without local traces. -/
def HeightLimit.charges (limit : HeightLimit) (skipLog : Nat)
    (heights : List (Option Nat)) : List Nat :=
  List.zipWith (· * ·) limit.coefficients (heights.map (paddedHeight skipLog))

theorem HeightLimit.covers_at {limit : HeightLimit} {airs : List Air}
    (cover : limit.covers airs = true) {i : Nat} {air : Air} (h : airs[i]? = some air) :
    air.id = i ∧ ∃ weight, limit.coefficients[i]? = some weight ∧
      air.interactions.length ≤ weight := by
  have hc := List.all_eq_true.mp cover _ (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨hc.1, ?_⟩
  cases hw : limit.coefficients[i]? with
  | none => simp [hw] at hc
  | some weight => exact ⟨weight, rfl, by simpa [hw] using hc.2⟩

private theorem flatMap_range_length {α : Type} (events : Nat → List α) (m : Nat) :
    ∀ n, (∀ i, i < n → (events i).length = m) →
      ((List.range n).flatMap events).length = n * m
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flatMap_range_length events m n (fun i hi => h i (by omega))]
    simp [h n (by omega), Nat.add_mul]

private theorem table_length_le_charge {a : Air} {s : AirShape} {params pvs : Array F}
    {h : Option Nat} {t : Option Trace} {es : List Event} {skipLog weight : Nat}
    (facts : TableFacts a s params pvs h t es) (hw : a.interactions.length ≤ weight) :
    es.length ≤ weight * paddedHeight skipLog h := by
  cases h with
  | none => simp [(facts.absent rfl).2.2.2]
  | some k =>
    obtain ⟨rows, ht, hsize, _⟩ := facts.present k rfl
    obtain ⟨events, hes, hrow⟩ := facts.rows
    have length_eq : es.length = rows.size * a.interactions.length := by
      rw [hes, ht]
      apply flatMap_range_length
      intro i hi
      rw [ht] at hrow
      exact row_length _ _ _ _ (hrow i hi)
    rw [length_eq, hsize, Nat.mul_comm]
    exact Nat.mul_le_mul hw (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

private theorem flatten_length_add_drop_sum_le {α : Type} (outputs : List (List α))
    (charges : List Nat)
    (pointwise : ∀ (i : Nat) (out : List α), outputs[i]? = some out → ∃ n, charges[i]? = some n ∧ out.length ≤ n) :
    outputs.flatten.length + (charges.drop outputs.length).sum ≤ charges.sum := by
  induction outputs generalizing charges with
  | nil => simp
  | cons out outputs ih =>
    obtain ⟨n, hn, hlen⟩ := pointwise 0 out rfl
    cases charges with
    | nil => simp at hn
    | cons charge charges =>
      have he : charge = n := Option.some.inj hn
      have htail := ih charges (fun i es hi => pointwise (i + 1) es hi)
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        List.drop_succ_cons, List.sum_cons]
      omega

/-- An accepted evaluation spends only the charges of its modeled AIRs.
The entire suffix of the VK's height charges remains available in the bound. -/
theorem evaluate_length_add_unmodeled_charges_lt {c : Circuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {limit : HeightLimit}
    (hlimit : limit ∈ c.limits) (cover : limit.covers c.airs = true)
    (ev : evaluate c params pvs heights traces = some events) :
    events.length + ((limit.charges c.skipLog heights).drop c.airs.length).sum <
      limit.threshold := by
  have ⟨shape, length_eq⟩ := evaluate_guard ev
  have hchecked : (limit.charges c.skipLog heights).sum < limit.threshold := by
    simp only [checkShape, Bool.and_eq_true] at shape
    have h := List.all_eq_true.mp shape.2.2 limit hlimit
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  obtain ⟨outputs, hm, rfl⟩ := evaluate_tables _ _ _ _ _ _ ev
  have houtlen : outputs.length = c.airs.length := by
    simp [mapM_length _ _ _ hm, length_eq]
  have budget := flatten_length_add_drop_sum_le outputs (limit.charges c.skipLog heights) (by
    intro i out hout
    have hi : i < outputs.length := (List.getElem?_eq_some_iff.mp hout).1
    have ha : i < c.airs.length := by omega
    have ht : i < traces.length := by omega
    have hentry : (c.airs.zip traces)[i]? = some (c.airs[i], traces[i]) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith,
        List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ht]
    obtain ⟨y, hy, hy'⟩ := mapM_getElem? _ _ _ hm i _ hentry
    have : y = out := Option.some.inj (hy'.symm.trans hout)
    subst y
    obtain ⟨_, _, log, _, _, hlog, facts⟩ := tableCall_facts _ _ _ _ _ _ _ hy
    obtain ⟨hid, weight, hweight, hle⟩ :=
      limit.covers_at cover (List.getElem?_eq_getElem ha)
    rw [hid] at hlog
    exact ⟨weight * paddedHeight c.skipLog log,
      by simp [HeightLimit.charges, List.getElem?_zipWith, hweight, hlog],
      table_length_le_charge facts hle⟩)
  rw [houtlen] at budget
  omega

end VLean.Swirl
