import Proof.CoreSoundness.Agreements.Environment
import Proof.CoreSoundness.ScopeDef

set_option autoImplicit false

namespace VLean.CoreSoundness

variable {names : Names}
variable {r : Nat → Nat} {k d : Nat}

theorem scopedBound {P : Nat → Prop} (e : Expr) (s : Scoped P e)
    (bound : e.fvb ≤ d) : Scoped (fun i => i < d) e := by
  induction e generalizing d <;> simp_all [Scoped, Expr.fvb, Nat.max_le]
  case fvar i t ih => exact ⟨by omega, ih (by omega)⟩

theorem fvbBound (e : Expr) (s : Scoped (fun i => i < d) e) : e.fvb ≤ d := by
  induction e <;> simp_all [Scoped, Expr.fvb, Nat.max_le] <;> omega

def extend (r : Nat → Nat) (d k i : Nat) := if i = d then k else r i

theorem termExtend {P : Nat → Prop} (e : Expr) (s : Scoped P e) (h : e.fvb ≤ d) :
    term names (extend r d k) e = term names r e := by
  have fresh := scopedBound e s h
  clear h s
  induction e <;> simp_all [term, Scoped, extend, Nat.ne_of_lt]

structure World where
  available : Nat → Prop
  index : Nat → Nat
  depth : Nat
  below : ∀ i, available i → index i < depth
  ordered : ∀ i j, available i → available j → i < j → index i < index j

def World.bind (w : World) (d : Nat) : World where
  available i := (w.available i ∧ i < d) ∨ i = d
  index := extend w.index d w.depth
  depth := w.depth + 1
  below := by
    rintro i (⟨hi, lt⟩ | rfl)
    · simpa [extend, Nat.ne_of_lt lt] using Nat.lt_succ_of_lt (w.below i hi)
    · simp [extend]
  ordered := by
    rintro i j (⟨hi, li⟩ | rfl) (⟨hj, lj⟩ | rfl) lt
    · simpa [extend, Nat.ne_of_lt li, Nat.ne_of_lt lj] using w.ordered i j hi hj lt
    · simpa [extend, Nat.ne_of_lt li] using w.below i hi
    all_goals omega

theorem scopedBind (w : World) (e : Expr) (s : Scoped w.available e) (h : e.fvb ≤ d) :
    Scoped (w.bind d).available e := by
  have bound := scopedBound e s h
  clear h
  induction e <;> simp_all [Scoped, World.bind]

def etaHead : Expr → Bool
  | .lam .. | .letE .. => false
  | _ => true

theorem neutral {f h : Expr} (n : Names) (r : Nat → Nat)
    (hd : (term n r f).getAppFn = term n r h) (guard : etaHead h = true)
    (closed : f.lbr = 0) : (term n r f).ioNeutral = true := by
  have noBvar (i : Nat) : (term n r f).getAppFn ≠ .bvar i := by
    clear hd guard
    induction f <;> simp_all [term, ConLeche.Expr.getAppFn, Expr.lbr]
  unfold ConLeche.Expr.ioNeutral
  rw [hd]
  cases h <;> simp_all [etaHead, term]

end VLean.CoreSoundness
