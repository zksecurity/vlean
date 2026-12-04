import Spec.Rules.LevelOrder
import Spec.CoreSoundness.Translation
import ConLeche.Kernel.Inductives.SumInstall

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

private def numeralLevel : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (numeralLevel n)

private theorem numeralOffset (n : Nat) : LOffset (numeralLevel n) .zero n := by
  induction n with
  | zero => exact .loffset_base _ fun _ h => nomatch h
  | succ n ih => exact .loffset_succ _ _ _ ih

private def height : Nat → ConLeche.Level
  | 0 => .zero
  | n + 1 => .succ (height n)

private theorem translateNumeral (names : Names) (n : Nat) : level names (numeralLevel n) = height n := by
  induction n <;> simp_all [numeralLevel,level,height]

private theorem simplifyHeight (n : Nat) : (height n).simplify = height n := by
  induction n <;> simp_all [height,ConLeche.Level.simplify]

private theorem exhaust (fuel : Nat) (r : ConLeche.Level) (diff : Int) :
    ConLeche.Level.leqCore fuel (height fuel) (.succ r) diff = none := by
  induction fuel generalizing diff with
  | zero => rw [ConLeche.Level.leqCore]
  | succ n ih =>
    rw [ConLeche.Level.leqCore]
    simp only [height,reduceCtorEq,false_and,↓reduceIte]
    rw [ConLeche.Level.rest]
    exact ih _

-- The constructor-field guard in checkStructFieldSortsI calls Level.leq even
-- at identical levels. A genuine geq-eq derivation can exhaust that comparison.
theorem fieldComparisonFuel (names : Names) :
    ∃ l : Level, Leq l l ∧ ConLeche.Level.leq (level names l) (level names l) = none := by
  let fuel := ConLeche.Level.defaultFuel
  let l := numeralLevel fuel
  have normal : LNorm l l := .lnorm_atom _ _ fuel (numeralOffset fuel) (.inl rfl)
  refine ⟨l,.geq_eq _ _ _ normal normal,?_⟩
  rw [show l = numeralLevel fuel from rfl,translateNumeral,ConLeche.Level.leq,simplifyHeight]
  exact exhaust fuel (height 9999) 0

end VLean.AdmissionSoundness
