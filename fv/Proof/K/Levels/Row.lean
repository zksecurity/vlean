import Proof.K.Levels.Air

/-! The constraints of AIR 8 on one live row: exactly one of the five kinds,
with the equations its gate enables. Range checks and lookups are separate. -/

set_option autoImplicit false
namespace VLean.K.Levels
open Swirl

/-- The constraint at position `k` of AIR 8 vanishes on an accepted row. -/
theorem zero_at {params : Array F} {r : Frame}
    (satisfied : ∀ e ∈ air.zeros, total params r e = 0) (k : Nat) {e : Swirl.Expr}
    (listed : zeros[k]? = some e) : total params r e = 0 :=
  satisfied e (List.mem_of_getElem? listed)

/-- The equations of a live row, by kind. Columns 28–33, 41–52 and 66–77 hold
the records read from the children, and are tied to the store in `Node`. -/
inductive Equations (row : Array F) : Prop
  | zero (kind : cell row 7 = 0) (x : cell row 8 = 0) (y : cell row 9 = 0)
      (lpb : cell row 10 = 0) (isZero : cell row 11 = 1) (positive : cell row 12 = 0)
  | param (kind : cell row 7 = 1) (gate : cell row 20 = 1) (y : cell row 9 = 0)
      (lpb : cell row 10 = 1 + cell row 8) (isZero : cell row 11 = 0)
      (positive : cell row 12 = 0)
  | succ (kind : cell row 7 = 2) (gate : cell row 25 = 1) (y : cell row 9 = 0)
      (lpb : cell row 10 = cell row 31) (isZero : cell row 11 = 0)
      (positive : cell row 12 = 1)
  | max (kind : cell row 7 = 3) (gate : cell row 36 = 1)
      (pick : cell row 53 = 0 ∨ cell row 53 = 1)
      (difference : cell row 54 = cell row 53 * (cell row 44 - cell row 50))
      (lpb : cell row 10 = cell row 50 + cell row 54)
      (isZero : cell row 11 = cell row 45 * cell row 51)
      (positive : cell row 12 = cell row 46 + cell row 52 - cell row 46 * cell row 52)
  | imax (kind : cell row 7 = 4) (gate : cell row 61 = 1)
      (pick : cell row 78 = 0 ∨ cell row 78 = 1)
      (difference : cell row 79 = cell row 78 * (cell row 69 - cell row 75))
      (lpb : cell row 10 = cell row 75 + cell row 79)
      (isZero : cell row 11 = cell row 76) (positive : cell row 12 = cell row 77)

/-- The `is_zero` gadget: the indicator is one exactly when the value vanishes. -/
private theorem indicator {x ind inv : F} (product : x * ind = 0)
    (inverse : x * inv - (1 + ind * -1) = 0) :
    (x = 0 ∧ ind = 1) ∨ (x ≠ 0 ∧ ind = 0) := by
  by_cases h : x = 0
  · subst h
    exact .inl ⟨rfl, by grind⟩
  · exact .inr ⟨h, ((babyBear_mul_eq_zero _ _).mp product).resolve_left h⟩

private theorem gated {g x : F} (on : g = 1) (h : g * x = 0) : x = 0 := by
  subst on
  simpa using h

private theorem eq_of_sub {a b : F} (h : a - b = 0) : a = b := by grind

private theorem kind_of_shift {k x : F} (h : -k + x = 0) : x = k := by grind

private theorem bit_of_shift {x : F} (h : x * (-1 + x) = 0) : x = 0 ∨ x = 1 :=
  babyBear_bit x (by grind)

private theorem selected {pick a b d : F} (h : pick * (a + b * -1) - d = 0) :
    d = pick * (a - b) := by grind

private theorem disjunction {out a b product : F} (h : out - (a + b + product * -1) = 0)
    (hp : a * b - product = 0) : out = a + b - a * b := by grind

theorem equations_of_row {params : Array F} {r : Frame}
    (satisfied : ∀ e ∈ air.zeros, total params r e = 0) (live : cell r.cur 0 = 1) :
    Equations r.cur := by
  have z (k : Nat) {e : Swirl.Expr} (listed : zeros[k]? = some e) : total params r e = 0 :=
    zero_at satisfied k listed
  have on {x : F} (h : cell r.cur 0 * x = 0) : x = 0 := gated live h
  have zeroKind := indicator (on (z 8 rfl)) (on (z 9 rfl))
  have paramKind := indicator (on (z 16 rfl)) (on (z 17 rfl))
  have succKind := indicator (on (z 25 rfl)) (on (z 26 rfl))
  have maxKind := indicator (on (z 34 rfl)) (on (z 35 rfl))
  have imaxKind := indicator (on (z 48 rfl)) (on (z 49 rfl))
  have zeroGate := z 10 rfl
  have paramGate := z 18 rfl
  have succGate := z 27 rfl
  have maxGate := z 36 rfl
  have imaxGate := z 50 rfl
  have recognized := z 60 rfl
  simp only [total] at zeroKind paramKind succKind maxKind imaxKind
  simp only [total, live, Fin.one_mul] at zeroGate paramGate succGate maxGate imaxGate recognized
  rcases zeroKind with ⟨kind, indicator⟩ | ⟨_, zeroOff⟩
  · have gate : cell r.cur 17 = 1 := (eq_of_sub zeroGate).symm.trans indicator
    have x := gated gate (z 12 rfl)
    have y := gated gate (z 11 rfl)
    have lpb := gated gate (z 13 rfl)
    have isZero := gated gate (z 14 rfl)
    have positive := gated gate (z 15 rfl)
    simp only [total] at x y lpb isZero positive
    exact .zero kind x y lpb (eq_of_sub isZero) positive
  rcases paramKind with ⟨kind, indicator⟩ | ⟨_, paramOff⟩
  · have gate : cell r.cur 20 = 1 := (eq_of_sub paramGate).symm.trans indicator
    have y := gated gate (z 19 rfl)
    have lpb := gated gate (z 22 rfl)
    have isZero := gated gate (z 23 rfl)
    have positive := gated gate (z 24 rfl)
    simp only [total] at y lpb isZero positive
    exact .param (kind_of_shift kind) gate y (eq_of_sub lpb) isZero positive
  rcases succKind with ⟨kind, indicator⟩ | ⟨_, succOff⟩
  · have gate : cell r.cur 25 = 1 := (eq_of_sub succGate).symm.trans indicator
    have y := gated gate (z 28 rfl)
    have lpb := gated gate (z 31 rfl)
    have isZero := gated gate (z 32 rfl)
    have positive := gated gate (z 33 rfl)
    simp only [total] at y lpb isZero positive
    exact .succ (kind_of_shift kind) gate y (eq_of_sub lpb) isZero (eq_of_sub positive)
  rcases maxKind with ⟨kind, indicator⟩ | ⟨_, maxOff⟩
  · have gate : cell r.cur 36 = 1 := (eq_of_sub maxGate).symm.trans indicator
    have bit := gated gate (z 40 rfl)
    have difference := z 41 rfl
    have lpb := gated gate (z 43 rfl)
    have zeroProduct := z 44 rfl
    have positiveProduct := z 45 rfl
    have isZero := gated gate (z 46 rfl)
    have positive := gated gate (z 47 rfl)
    simp only [total] at bit difference lpb zeroProduct positiveProduct isZero positive
    exact .max (kind_of_shift kind) gate (bit_of_shift bit) (selected difference)
      (eq_of_sub lpb) ((eq_of_sub isZero).trans (eq_of_sub zeroProduct).symm)
      (disjunction positive positiveProduct)
  rcases imaxKind with ⟨kind, indicator⟩ | ⟨_, imaxOff⟩
  · have gate : cell r.cur 61 = 1 := (eq_of_sub imaxGate).symm.trans indicator
    have bit := gated gate (z 54 rfl)
    have difference := z 55 rfl
    have lpb := gated gate (z 57 rfl)
    have isZero := gated gate (z 58 rfl)
    have positive := gated gate (z 59 rfl)
    simp only [total] at bit difference lpb isZero positive
    exact .imax (kind_of_shift kind) gate (bit_of_shift bit) (selected difference)
      (eq_of_sub lpb) (eq_of_sub isZero) (eq_of_sub positive)
  · rw [← eq_of_sub zeroGate, ← eq_of_sub paramGate, ← eq_of_sub succGate, ← eq_of_sub maxGate,
      ← eq_of_sub imaxGate, zeroOff, paramOff, succOff, maxOff, imaxOff] at recognized
    exact absurd recognized (by decide)

end VLean.K.Levels
