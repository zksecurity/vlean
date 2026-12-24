import Proof.L.Boundary
import Proof.L.Signs
import Proof.J0.Path
import Proof.J0.Double
import Proof.J0.Range

set_option autoImplicit false
namespace VLean.L
open Swirl

theorem air2_eq : Generated.air2 = J0.Generated.air2 := rfl
theorem air21_eq : Generated.air21 = J0.Generated.air21 := rfl
theorem air40_eq : Generated.air40 = J0.Generated.air40 := rfl
theorem air43_eq : Generated.air43 = J0.Generated.air43 := rfl

theorem air46_eq : Generated.air46 = { J0.Generated.air42 with id := 46 } := rfl

private def readsParamsBelow (bound : Nat) : Expr → Bool
  | .param i => i < bound
  | .add a b | .sub a b | .mul a b => readsParamsBelow bound a && readsParamsBelow bound b
  | .neg a => readsParamsBelow bound a
  | _ => true

private theorem eval_agrees {p q : Array F} {bound : Nat}
    (agree : ∀ i < bound, p[i]? = q[i]?) (r : Frame) (e : Expr)
    (below : readsParamsBelow bound e = true) : eval p r e = eval q r e := by
  induction e with
  | param i => exact agree i (of_decide_eq_true below)
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    have hb := below
    simp only [readsParamsBelow, Bool.and_eq_true] at hb
    simp only [eval, ia hb.1, ib hb.2]
  | neg a ia => simp only [eval, ia below]
  | _ => rfl

private theorem mapM_agrees {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem all_agrees {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem row_agrees {p q : Array F} {a : Air} {bound : Nat}
    (agree : ∀ i < bound, p[i]? = q[i]?) (r : Frame)
    (zs : ∀ e ∈ a.zeros, readsParamsBelow bound e = true)
    (is : ∀ i ∈ a.interactions, readsParamsBelow bound i.count = true ∧
      ∀ e ∈ i.message, readsParamsBelow bound e = true) :
    row a p r = row a q r := by
  unfold row
  have zh : a.zeros.all (fun e => eval p r e == some 0) =
      a.zeros.all (fun e => eval q r e == some 0) := by
    apply all_agrees
    intro e he
    rw [eval_agrees agree r e (zs e he)]
  rw [zh]
  congr 1
  funext _
  apply mapM_agrees
  intro i hi
  obtain ⟨cnt, msg⟩ := is i hi
  have hm : i.message.mapM (eval p r) = i.message.mapM (eval q r) := by
    apply mapM_agrees
    intro e he
    exact eval_agrees agree r e (msg e he)
  rw [hm, eval_agrees agree r i.count cnt]

private theorem prefix_agrees {s : Setup} (hs : s.Sized) :
    ∀ i < 8, s.params[i]? = s.accumulator.params[i]? := by
  intro i hi
  have hn := hs.1.1
  simp only [Setup.params, J0.Setup.params, List.getElem?_toArray, List.append_assoc]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

theorem path_row {s : Setup} (hs : s.Sized) {r : Frame} {out : List Event}
    (h : row Generated.air43 s.params r = some out) :
    row J0.Generated.air43 s.accumulator.params r = some out := by
  rw [← air43_eq, ← row_agrees (prefix_agrees hs) r (by decide +kernel) (by decide +kernel)]
  exact h

theorem double_row {s : Setup} (hs : s.Sized) {r : Frame} {out : List Event}
    (h : row Generated.air46 s.params r = some out) :
    row J0.Generated.air42 s.accumulator.params r = some out := by
  have sameId : row Generated.air46 s.accumulator.params r =
      row J0.Generated.air42 s.accumulator.params r := rfl
  rw [← sameId, ← row_agrees (prefix_agrees hs) r (by decide +kernel) (by decide +kernel)]
  exact h

theorem air46_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air46 params r = some out) : J0.Signed out [17, 2, 84] [84] :=
  J0.double_signed h

private theorem counter_height {a : Air} {s : AirShape} {params pvs : Array F}
    {k : Nat} {rows : Trace} {es : List Event} {last : F}
    (h : table a s params pvs (some k) (some rows) = some es) (hk : k ≤ 21)
    (start : Expr.mul .first (.cur 0) ∈ a.zeros)
    (step : Expr.mul .transition (.sub (.add (.cur 0) (.lit 1)) (.next 0)) ∈ a.zeros)
    (stop : Expr.mul .last (.sub (.cur 0) (.lit last)) ∈ a.zeros)
    (bound : last.val < 2 ^ 19) : k ≤ 19 := by
  have facts := table_facts _ _ _ _ _ _ _ h
  obtain ⟨_, eq, size, _⟩ := facts.present k rfl
  cases eq
  obtain ⟨events, _, hr⟩ := facts.rows
  simp only [Option.getD_some] at hr size
  have pos : 0 < rows.size := size ▸ Nat.two_pow_pos k
  have count (i : Nat) (hi : i < rows.size) :
      cell (frameAt rows pvs i).cur 0 = ofNat i := by
    induction i with
    | zero =>
      have hz := row_zero (hr 0 hi) start
      change cell (frameAt rows pvs 0).cur 0 = (0 : F)
      simpa [total, frameAt_first] using hz
    | succ i ih =>
      have hz := row_zero (hr i (by omega)) step
      have hlast : (frameAt rows pvs i).last = false := by
        simp only [frameAt_last, beq_eq_false_iff_ne]
        omega
      have next : (frameAt rows pvs i).next = (frameAt rows pvs (i + 1)).cur := by
        simp only [frameAt, Nat.mod_eq_of_lt hi]
      simp only [total, hlast, Bool.false_eq_true, ite_false, one_mul, next, ih (by omega)] at hz
      have inc : ofNat i + 1 = ofNat (i + 1) := by
        apply Fin.ext
        simp [ofNat, Fin.val_add, Nat.mod_add_mod]
      rw [inc] at hz
      grind
  have hz := row_zero (hr (rows.size - 1) (by omega)) stop
  have lastRow : (frameAt rows pvs (rows.size - 1)).last = true := by
    simp only [frameAt_last, beq_iff_eq]
    omega
  simp only [total, lastRow, ite_true, one_mul] at hz
  rw [count _ (by omega)] at hz
  have lastEq : ofNat (rows.size - 1) = last := by grind
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he := congrArg Fin.val lastEq
  change (rows.size - 1) % 2013265921 = last.val at he
  have small : rows.size - 1 < 2013265921 := by omega
  rw [Nat.mod_eq_of_lt small] at he
  by_contra!
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ k)
  omega

theorem range_height {s : AirShape} {params pvs : Array F}
    {k : Nat} {rows : Trace} {es : List Event}
    (h : table Generated.air21 s params pvs (some k) (some rows) = some es)
    (hk : k ≤ 21) : k ≤ 19 :=
  counter_height (last := 255) h hk (by decide) (by decide) (by decide) (by decide)

theorem power_height {s : AirShape} {params pvs : Array F}
    {k : Nat} {rows : Trace} {es : List Event}
    (h : table Generated.air40 s params pvs (some k) (some rows) = some es)
    (hk : k ≤ 21) : k ≤ 19 :=
  counter_height (last := 31) h hk (by decide) (by decide) (by decide) (by decide)

#print axioms path_row
#print axioms double_row

end VLean.L
