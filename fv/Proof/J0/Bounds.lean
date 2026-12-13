/-
The number of events of an accepted J0 evaluation is below the BabyBear
characteristic, so event counts cannot wrap around in the field. Each
trace has at most `2^maxLog` rows and each row yields one event per
interaction of its AIR. The bound holds for any circuit; it is specialized
to the generated one at the end.
-/
import Proof.J0.Ports
import Proof.Swirl.Tables

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-! ## Heights allowed by the shape check -/

private theorem checkShape_height (c : Circuit) (pvs : List (Array F))
    (heights : List (Option Nat)) (h : checkShape c pvs heights = true)
    (i : Nat) (s : AirShape) (pv : Array F) (k : Nat)
    (hs : c.shapes[i]? = some s) (hpv : pvs[i]? = some pv)
    (hh : heights[i]? = some (some k)) : k ≤ c.maxLog := by
  simp only [checkShape, Bool.and_eq_true] at h
  have hall := h.1.2
  have hz : (c.shapes.zip (heights.zip pvs))[i]? = some (s, some k, pv) := by
    rw [List.getElem?_zip_eq_some]
    refine ⟨hs, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨hh, hpv⟩
  have := List.all_eq_true.mp hall (s, some k, pv) (List.mem_of_getElem? hz)
  simp at this
  exact this.1

/-! ## Events of one table -/

private theorem flatMap_range_length {α : Type} (events : Nat → List α) (m : Nat) :
    ∀ n, (∀ i, i < n → (events i).length = m) →
      ((List.range n).flatMap events).length = n * m
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flatMap_range_length events m n (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h n (by omega), Nat.add_mul, Nat.one_mul]

private theorem table_length {a : Air} {s : AirShape} {params pvs : Array F}
    {h : Option Nat} {t : Option Trace} {es : List Event} {L : Nat}
    (hf : TableFacts a s params pvs h t es) (hL : ∀ k, h = some k → k ≤ L) :
    es.length ≤ a.interactions.length * 2 ^ L := by
  cases h with
  | none => rw [(hf.absent rfl).2.2.2]; simp
  | some k =>
    obtain ⟨rows, ht, hsize, _⟩ := hf.present k rfl
    obtain ⟨events, hes, hrow⟩ := hf.rows
    have hlen : es.length = rows.size * a.interactions.length := by
      rw [hes, ht]
      apply flatMap_range_length
      intro i hi
      rw [ht] at hrow
      exact row_length _ _ _ _ (hrow i hi)
    rw [hlen, hsize, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hL k rfl))

/-! ## Events of a circuit -/

private theorem flatten_length_le {α β : Type} (f : α → Option (List β)) (w : α → Nat)
    (B : Nat) :
    ∀ (xs : List α) (ys : List (List β)), xs.mapM f = some ys →
      (∀ x ∈ xs, ∀ out, f x = some out → out.length ≤ w x * B) →
      ys.flatten.length ≤ (xs.map w).sum * B
  | [], ys, h, _ => by rw [mapM_nil_some] at h; subst h; simp
  | x :: xs, ys, h, hb => by
    obtain ⟨y, zs, hy, hz, rfl⟩ := (mapM_cons_some f x xs ys).mp h
    have h1 := hb x List.mem_cons_self y hy
    have h2 := flatten_length_le f w B xs zs hz
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [Nat.add_mul]
    omega

private theorem evaluate_length (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (es : List Event)
    (h : evaluate c params pvs heights witness = some es) :
    es.length ≤ (c.airs.map (·.interactions.length)).sum * 2 ^ c.maxLog := by
  have hguard : checkShape c pvs heights = true ∧ c.airs.length = witness.length := by
    simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hg, _⟩ := h
    simpa using guard_some hg
  obtain ⟨outputs, hm, rfl⟩ := evaluate_tables c params pvs heights witness es h
  have hb := flatten_length_le (tableCall c params pvs heights)
    (fun e => e.1.interactions.length) (2 ^ c.maxLog) _ outputs hm (by
      rintro ⟨a, t⟩ _ out hout
      obtain ⟨s, pv, ht, hs, hpv, hht, hfacts⟩ := tableCall_facts c params pvs heights a t out hout
      exact table_length hfacts fun k hk =>
        checkShape_height c pvs heights hguard.1 a.id s pv k hs hpv (hk ▸ hht))
  have hmap : ((c.airs.zip witness).map fun e => e.1.interactions.length) =
      c.airs.map (·.interactions.length) := by
    calc ((c.airs.zip witness).map fun e => e.1.interactions.length)
        = ((c.airs.zip witness).map Prod.fst).map (·.interactions.length) := by
          rw [List.map_map]; rfl
      _ = c.airs.map (·.interactions.length) := by
          rw [List.map_fst_zip (by omega)]
  rwa [hmap] at hb

/-! ## Events of the children -/

private theorem events_length (c : Child) (hc : c.Sized) (slot : F) :
    (c.events slot).length = 84 := by
  obtain ⟨hk, ⟨hb, ha⟩, _, _⟩ := hc
  simp [Child.events, pvEvents, Roots.values, hk, hb, ha]

private theorem childEvents_length_le (a : Child) (b : Option Child) (ha : a.Sized)
    (hb : ∀ c ∈ b, c.Sized) : (childEvents a b).length ≤ 168 := by
  have h1 := events_length a ha 0
  cases b with
  | none => simp [childEvents, h1]
  | some c =>
    have h2 := events_length c (hb c rfl) 1
    simp [childEvents, h1, h2]

/-! ## The bound -/

theorem event_bound {s : Setup} {p : Pins} {a : Child} {b : Option Child} {out : Roots}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {stock events : List Event}
    (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized) (hs : stock.length ≤ 1024 * 2 ^ 19)
    (ev : evaluate Generated.circuit s.params (publicValues p out) heights witness =
      some events) :
    (events ++ (childEvents a b ++ stock)).length < 2013265921 := by
  have h1 := evaluate_length Generated.circuit s.params (publicValues p out) heights witness
    events ev
  have hmax : Generated.circuit.maxLog = 19 := rfl
  have hsum : (Generated.circuit.airs.map (·.interactions.length)).sum = 137 := by decide
  rw [hmax, hsum] at h1
  have h2 := childEvents_length_le a b ha hb
  simp only [List.length_append]
  omega

end VLean.J0
