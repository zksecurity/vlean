import Spec.Rules.LevelOrder

/-! The measure along which the level normalization rows descend. A row of
LNorm, LArg, LNList or LDom requests facts of the same four relations only at
levels of smaller size, or at the same level in a fixed order of the relations. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Core

def size : Level → Nat
  | .zero => 0
  | .param _ => 0
  | .succ u => size u + 1
  | .max u v => size u + size v + 1
  | .imax u v => size u + size v + 1

theorem size_succ (u : Level) : size (.succ u) = size u + 1 := rfl

theorem size_max (u v : Level) : size (.max u v) = size u + size v + 1 := rfl

theorem size_imax (u v : Level) : size (.imax u v) = size u + size v + 1 := rfl

def normTop : Level → Nat
  | .max _ _ => 2
  | _ => 0

def domTop : Level → Nat
  | .max _ _ => 0
  | _ => 1

/-- At a `max` the normal form is built from the list and the domination of
the same level. At another level the domination is built from the normal form. -/
def normRank (u : Level) : Nat := 3 * size u + normTop u

def argRank (u : Level) : Nat := 3 * size u

def listRank (u : Level) : Nat := 3 * size u + 1

def domRank (u : Level) : Nat := 3 * size u + domTop u

theorem normTop_le (u : Level) : normTop u ≤ 2 := by
  cases u <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem domTop_le (u : Level) : domTop u ≤ 1 := by
  cases u <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem normTop_max (u v : Level) : normTop (.max u v) = 2 := rfl

theorem domTop_max (u v : Level) : domTop (.max u v) = 0 := rfl

theorem normTop_leaf {u : Level} (leaf : nonMax u) : normTop u = 0 := by
  cases u with
  | max a b => exact absurd rfl (leaf a b)
  | _ => rfl

theorem domTop_leaf {u : Level} (leaf : nonMax u) : domTop u = 1 := by
  cases u with
  | max a b => exact absurd rfl (leaf a b)
  | _ => rfl

/-- An offset level is its base or strictly larger. -/
theorem offset_size {l b : Level} {n : Nat} (h : LOffset l b n) : l = b ∨ size b < size l := by
  induction h with
  | loffset_base a _ => exact .inl rfl
  | loffset_succ a b n _ ih =>
    refine .inr ?_
    rw [size_succ]
    rcases ih with same | lt
    · rw [same]
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt lt

theorem flat_size {m t : Level} (h : LFlat m t) : size t ≤ size m := by
  induction h with
  | lflat_leaf t _ => exact Nat.le_refl _
  | lflat_l a b t _ ih =>
    rw [size_max]
    omega
  | lflat_r a b t _ ih =>
    rw [size_max]
    omega

/-- A leaf of a `max` is strictly smaller than the `max`. -/
theorem flat_max_size {a b t : Level} (h : LFlat (.max a b) t) : size t < size (.max a b) := by
  rw [size_max]
  cases h with
  | lflat_leaf _ leaf => exact absurd rfl (leaf _ _)
  | lflat_l _ _ _ child =>
    have := flat_size child
    omega
  | lflat_r _ _ _ child =>
    have := flat_size child
    omega

end VLean.K.LevelNorm
