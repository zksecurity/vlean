import Spec.DefEqInclusion.Agreement

set_option autoImplicit false

namespace VLean.Inclusion

variable {p : Buses} {names : Names} {env : ConLeche.Env}
variable {r : Nat → Nat} {k d : Nat}

theorem scopedMono {P Q : Nat → Prop} (e : Expr) (h : ∀ i, P i → Q i)
    (s : Scoped P e) : Scoped Q e := by
  induction e <;> simp_all [Scoped]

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

theorem scopedExtend (e : Expr) (s : Scoped (fun i => r i < k) e) :
    Scoped (fun i => extend r d k i < k+1) e := by
  apply scopedMono e _ s
  intro i hi
  simp only [extend]
  split <;> omega

theorem opened (ag : Agreement p names env) {b a o : Expr}
    (hi : p.inst b [.fvar d a] 0 o)
    (sb : Scoped (fun i => r i < k) b) (sa : Scoped (fun i => r i < k) a)
    (fb : b.fvb ≤ d) (fa : a.fvb ≤ d) :
    term names (extend r d k) o =
      (term names r b).instantiate1 (.fvar k (term names r a)) ∧
    Scoped (fun i => extend r d k i < k+1) o := by
  constructor
  · rw [ag.opening _ _ _ _ hi]
    simp [term, termExtend b sb fb, termExtend a sa fa, extend]
  · apply ag.openScope _ _ _ _ hi (scopedExtend b sb)
    exact ⟨by simp [extend], fa, scopedExtend a sa⟩

private theorem zeroSimplify (n : Names) (u : Level) (h : u.isZero = true) :
    (level n u).simplify = .zero := by
  induction u <;> simp_all [Level.isZero, level, ConLeche.Level.simplify, ConLeche.Level.combining]

theorem equivZero (n : Names) (u : Level) (h : u.isZero = true) :
    (level n u).isEquiv .zero = some true := by
  simp [ConLeche.Level.isEquiv, zeroSimplify n u h, ConLeche.Level.simplify]

theorem neutral {f h : Expr} (n : Names) (r : Nat → Nat)
    (hd : (term n r f).getAppFn = term n r h) (guard : etaHead h = true)
    (closed : f.lbr = 0) : (term n r f).ioNeutral = true := by
  have noBvar (i : Nat) : (term n r f).getAppFn ≠ .bvar i := by
    clear hd guard
    induction f <;> simp_all [term, ConLeche.Expr.getAppFn, Expr.lbr]
  unfold ConLeche.Expr.ioNeutral
  rw [hd]
  cases h <;> simp_all [etaHead, term]

end VLean.Inclusion
