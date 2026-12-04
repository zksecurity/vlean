import ConLeche.Kernel.Level
import Spec.CoreSoundness.Translation
import Spec.Rules.LevelOrder

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core

-- Universe parameters in the circuit are positional. At a use site the assignment
-- at position i is the ambient assignment at the name chosen for that position.
def value (assignment : Nat → Nat) : Level → Nat
  | .zero => 0
  | .param i => assignment i
  | .succ u => value assignment u + 1
  | .max u v => max (value assignment u) (value assignment v)
  | .imax u v => if value assignment v = 0 then 0 else max (value assignment u) (value assignment v)

variable (ρ : Nat → Nat)

theorem readLevel (names : Names) (φ : ConLeche.Name → Nat) (u : Level) :
    (level names u).eval φ = value (fun i => φ (names.levelParam i)) u := by
  induction u <;> simp_all [level, value, ConLeche.Level.eval]

theorem lookupLevel {xs : List Level} {i : Nat} {u : Level} (h : LGet xs i u) :
    xs[i]? = some u := by
  induction h with
  | lget_last p x i len => simp at len; subst i; simp
  | lget_prev p x tail i before entry ih =>
    simp at before
    rw [List.getElem?_append, ite_eq_left before, ih]

theorem offsetValue {u b : Level} {k : Nat} (h : LOffset u b k) :
    value ρ u = value ρ b + k := by
  induction h <;> simp_all [value, Nat.add_assoc]

theorem positiveValue (u : Level) (h : positive u = true) : 0 < value ρ u := by
  induction u with
  | max a b ih jh =>
    rcases Bool.or_eq_true_iff.mp h with l | r
    · exact Nat.lt_of_lt_of_le (ih l) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (jh r) (Nat.le_max_right _ _)
  | imax a b ih jh => have hb := jh h; simp [value, Nat.ne_of_gt hb]; omega
  | _ => simp_all [positive, value]

theorem maxValue {a b out : Level} (h : LMaxS a b out) :
    value ρ out = max (value ρ a) (value ρ b) := by
  cases h with
  | lmax_absorb_l _ _ _ child | lmax_absorb_r _ _ _ child =>
    rcases child with rfl | rfl <;> simp [value] <;> omega
  | lmax_explicit _ _ _ _ l r | lmax_offset _ _ _ _ _ l r =>
    split <;> simp [offsetValue ρ l, offsetValue ρ r] <;> omega
  | _ => simp [value]

theorem imaxValue {a b out : Level} (h : LIMaxS a b out) :
    value ρ out = value ρ (.imax a b) := by
  cases h with
  | limax_pos a b out pos h =>
    simp [value, Nat.ne_of_gt (positiveValue ρ b pos), maxValue ρ h]
  | _ => simp [value] <;> split <;> omega

def listMax : List Level → Nat
  | [] => 0
  | u :: us => max (value ρ u) (listMax us)

private theorem listMaxSnoc (xs : List Level) (u : Level) :
    listMax ρ (xs ++ [u]) = max (listMax ρ xs) (value ρ u) := by
  induction xs <;> simp_all [listMax, Nat.max_assoc]

private theorem getMax {xs : List Level} {i : Nat} {u : Level} (h : LGet xs i u) :
    value ρ u ≤ listMax ρ xs := by
  induction h <;> rw [listMaxSnoc] <;> omega

private theorem flatValue {a b : Level} (h : LFlat a b) : value ρ b ≤ value ρ a := by
  induction h <;> simp_all [value] <;> omega

private theorem domNValue {a : Level} {xs : List Level} (h : LDomN a xs) :
    value ρ a ≤ listMax ρ xs := by
  induction h with
  | ldomn_max => simp_all [value, Nat.max_le]
  | ldomn_leaf a x ba bx xs i ka kx leaf entry left right le base =>
    have := getMax ρ entry
    have := offsetValue ρ left
    have := offsetValue ρ right
    rcases base with rfl | rfl <;> simp [value] at * <;> omega

theorem normValue {a b : Level} (h : LNorm a b) : value ρ a = value ρ b := by
  induction h using LNorm.rec
      (motive_2 := fun a x _ => value ρ x ≤ value ρ a)
      (motive_3 := fun r k xs out _ _ _ =>
        value ρ out = listMax ρ xs + k ∧ listMax ρ xs ≤ value ρ r)
      (motive_4 := fun a xs _ => value ρ a ≤ listMax ρ xs) with
  | lnorm_atom => rfl
  | lnorm_imax _ _ _ _ _ _ _ _ _ _ off _ _ combine inner outer ih jh =>
    rw [offsetValue ρ off, offsetValue ρ outer, ← Nat.add_assoc, ← offsetValue ρ inner,
      imaxValue ρ combine]
    simp [value, ih, jh]
  | lnorm_max _ _ _ _ _ _ _ _ off _ _ sorted dom =>
    have := offsetValue ρ off
    omega
  | lnorm_arg _ _ _ _ _ leaf _ entry ih =>
    have := flatValue ρ leaf
    have := flatValue ρ entry
    omega
  | lnlist_one _ _ _ _ _ _ _ off shift ih =>
    simp [listMax, offsetValue ρ off, offsetValue ρ shift, Nat.add_assoc] at *; omega
  | lnlist_snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ off _ _ _ _ shift combine _ _ ih jh =>
    have := offsetValue ρ off
    have := offsetValue ρ shift
    rw [maxValue ρ combine, listMaxSnoc]
    omega
  | ldom_max _ _ _ _ _ ih jh => exact Nat.max_le.mpr ⟨ih,jh⟩
  | ldom_leaf _ _ _ _ _ dom ih => rw [ih]; exact domNValue ρ dom

theorem arrayValue {us vs : List Level} (h : LevelEqArray us vs) :
    us.map (value ρ) = vs.map (value ρ) := by
  induction h with
  | lvleqa_nil => rfl
  | lvleqa_snoc _ _ _ _ _ _ h ih =>
    rcases h with rfl | ⟨hu, hv⟩
    · simp [ih]
    · simp [ih, normValue ρ hu, normValue ρ hv]

theorem leqValue {u v : Level} (h : Leq u v) : value ρ u ≤ value ρ v := by
  induction h with
  | geq_eq _ _ _ b s =>
    rw [normValue ρ s, normValue ρ b]
    exact Nat.le_refl _
  | geq_zero _ _ s => rw [normValue ρ s]; exact Nat.zero_le _
  | geq_max_r _ _ _ _ _ b s _ _ l r | geq_imax_r _ _ _ _ _ b s _ _ l r =>
    rw [normValue ρ s, normValue ρ b]; simp [value] <;> (try split) <;> omega
  | geq_max_l _ _ _ _ _ _ b s _ c _ ih =>
    rw [normValue ρ s, normValue ρ b]; rcases c with rfl | rfl <;> simp [value] <;> omega
  | geq_imax_l _ _ _ _ _ b s _ _ _ ih =>
    rw [normValue ρ s, normValue ρ b]; simp [value]; split <;> omega
  | geq_offset _ _ _ _ _ _ _ _ b s _ _ _ l r base off =>
    rw [normValue ρ s, normValue ρ b, offsetValue ρ l, offsetValue ρ r]
    rcases base with rfl | rfl <;> simp [value] <;> omega
  | geq_succ _ _ _ _ _ _ _ b s _ _ _ l r _ _ ih =>
    rw [normValue ρ s, normValue ρ b, offsetValue ρ l, offsetValue ρ r]; omega

theorem closedLevel {u : Level} (h : lpb u = 0) (τ : Nat → Nat) : value ρ u = value τ u := by
  induction u <;> simp_all [lpb, value]

theorem substituteLevel {u v : Level} {us : List Level} (h : LInstLS u us v)
    (τ : Nat → Nat) (lookup : ∀ i x, LGet us i x → τ i = value ρ x) :
    value ρ v = value τ u := by
  induction h with
  | linstls_skip _ _ h => exact closedLevel ρ h τ
  | linstls_param _ _ _ h => exact (lookup _ _ h).symm
  | linstls_succ _ _ _ _ ih => simp [value, ih lookup]
  | linstls_max _ _ _ _ _ _ _ _ _ c ih jh => rw [maxValue ρ c]; simp [value, ih lookup, jh lookup]
  | linstls_imax _ _ _ _ _ _ _ _ _ c ih jh => rw [imaxValue ρ c]; simp [value, ih lookup, jh lookup]

theorem substituteArray {xs ys us : List Level} (h : LInstAS xs us ys)
    (τ : Nat → Nat) (lookup : ∀ i x, LGet us i x → τ i = value ρ x) :
    ys.map (value ρ) = xs.map (value τ) := by
  induction h with
  | linstas_nil => rfl
  | linstas_snoc _ _ _ _ _ _ e ih => simp [ih lookup, substituteLevel ρ e τ lookup]

theorem zeroEval (n : Names) (φ : ConLeche.Name → Nat) {u : Level} (h : Zero u) :
    (level n u).eval φ = 0 := by
  rw [readLevel]
  induction h <;> simp_all [value]

theorem positiveEval (n : Names) (φ : ConLeche.Name → Nat) {u : Level} (h : Pos u) :
    0 < (level n u).eval φ := by
  rw [readLevel]
  induction h <;> simp_all [value] <;> (first | omega | (split <;> omega))

theorem parameterArray {us : List Level} {start : Nat} (h : LevelParams us start) :
    us = (List.range us.length).map (fun i => Level.param (start + i)) := by
  induction h with
  | lparams_nil => rfl
  | lparams_snoc p u start entry _ ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.range_succ,
      List.map_append,List.map_cons,List.map_nil]
    rw [← ih]
    simp [← Nat.add_assoc] at entry
    rw [entry]

end VLean.CoreSoundness
