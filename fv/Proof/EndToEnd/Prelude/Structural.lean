import ConLeche.Kernel.CheckDecl

/-! Structurally recursive forms of the few specification functions the
kernel cannot unfold: those defined by well-founded recursion, and the two
range fields that read the opaque hash word. Each is equal to the original. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche

/-! ## Bulk instantiation -/

private def instGo (enter : Expr → List Expr → Nat → Expr) (vs : List Expr) : Expr → Nat → Expr
  | .bvar j, d =>
    if j < d then .bvar j
    else match vs[j - d]? with
      | some v => enter v (vs.take (j - d)) d
      | none => .bvar (j - vs.length)
  | .fvar idx ty, _ => .fvar idx ty
  | .sort u, _ => .sort u
  | .const n us, _ => .const n us
  | .app f a, d => .app (instGo enter vs f d) (instGo enter vs a d)
  | .lam ty body, d => .lam (instGo enter vs ty d) (instGo enter vs body (d + 1))
  | .forallE ty body, d => .forallE (instGo enter vs ty d) (instGo enter vs body (d + 1))
  | .letE ty val body, d =>
    .letE (instGo enter vs ty d) (instGo enter vs val d) (instGo enter vs body (d + 1))
  | .lit l, _ => .lit l
  | .proj s i e, d => .proj s i (instGo enter vs e d)

private def instRounds : Nat → Expr → List Expr → Nat → Expr
  | 0, e, _, _ => e
  | n + 1, e, vs, d => instGo (instRounds n) vs e d

/-- `Expr.instantiateList` by recursion on the list's length, then the term. -/
def instantiateList (e : Expr) (vs : List Expr) (d : Nat := 0) : Expr :=
  instRounds (vs.length + 1) e vs d

private theorem instRounds_eq : ∀ (n : Nat) (e : Expr) (vs : List Expr) (d : Nat),
    vs.length < n → instRounds n e vs d = Expr.instantiateList e vs d
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, vs, d, h => by
    unfold instRounds
    induction e generalizing d with
    | bvar j =>
      rw [instGo, Expr.instantiateList]
      by_cases hj : j < d
      · simp [hj]
      by_cases hv : j - d < vs.length
      · simp only [hj, hv, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem]
        exact instRounds_eq n _ _ _ (by simp [List.length_take]; omega)
      · simp [hj, hv]
    | fvar _ _ => simp [instGo, Expr.instantiateList]
    | sort _ => simp [instGo, Expr.instantiateList]
    | const _ _ => simp [instGo, Expr.instantiateList]
    | lit _ => simp [instGo, Expr.instantiateList]
    | app _ _ hf ha => rw [instGo, Expr.instantiateList, hf, ha]
    | lam _ _ hf ha => rw [instGo, Expr.instantiateList, hf, ha]
    | forallE _ _ hf ha => rw [instGo, Expr.instantiateList, hf, ha]
    | letE _ _ _ h₁ h₂ h₃ => rw [instGo, Expr.instantiateList, h₁, h₂, h₃]
    | proj _ _ _ he => rw [instGo, Expr.instantiateList, he]

theorem instantiateList_eq : @Expr.instantiateList = @instantiateList := by
  funext e vs d
  exact (instRounds_eq _ e vs d (Nat.lt_succ_self _)).symm

/-! ## Free-variable scopes -/

private def scopedBelow : Expr → Nat → Bool
  | .fvar idx ty, d => idx < d && scopedBelow ty idx
  | .app f a, d => scopedBelow f d && scopedBelow a d
  | .lam ty body, d => scopedBelow ty d && scopedBelow body d
  | .forallE ty body, d => scopedBelow ty d && scopedBelow body d
  | .letE ty val body, d => scopedBelow ty d && scopedBelow val d && scopedBelow body d
  | .proj _ _ e, d => scopedBelow e d
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => true

/-- `Expr.wscopedB` by recursion on the term. -/
def wscopedB (d : Nat) (e : Expr) : Bool := scopedBelow e d

theorem wscopedB_eq : @Expr.wscopedB = @wscopedB := by
  funext d e
  unfold wscopedB
  induction e generalizing d <;> simp_all [scopedBelow, Expr.wscopedB]

/-- `Expr.fvarLeaves` by recursion on the term. -/
def fvarLeaves : Expr → List (Nat × Expr)
  | .fvar idx ty => (idx, ty) :: fvarLeaves ty
  | .app f a => fvarLeaves f ++ fvarLeaves a
  | .lam ty b | .forallE ty b => fvarLeaves ty ++ fvarLeaves b
  | .letE t v b => fvarLeaves t ++ fvarLeaves v ++ fvarLeaves b
  | .proj _ _ e => fvarLeaves e
  | _ => []

theorem fvarLeaves_eq : @Expr.fvarLeaves = @fvarLeaves := by
  funext e
  induction e <;> simp_all [fvarLeaves, Expr.fvarLeaves]

theorem bvarB_eq : @Expr.bvarB = @Expr.bvarBound := funext Expr.bvarB_eq

theorem fvarB_eq : @Expr.fvarB = @Expr.fvarRange := funext Expr.fvarB_eq

/-! ## Universe comparison -/

section
variable (le : Level → Level → Int → Option Bool)

private def splitParam (p : Name) (l r : Level) (diff : Int) : Option Bool := do
  if ← le (Level.simplify (Level.subst [p] [.zero] l)) (Level.simplify (Level.subst [p] [.zero] r)) diff then
    le (Level.simplify (Level.subst [p] [.succ (.param p)] l))
      (Level.simplify (Level.subst [p] [.succ (.param p)] r)) diff
  else pure false

private def imaxRules (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .imax _ (.param p), _ => splitParam le p l r diff
  | _, .imax _ (.param p) => splitParam le p l r diff
  | .imax a (.imax x y), _ => le (.max (.imax a y) (.imax x y)) r diff
  | .imax a (.max x y), _ => le (Level.simplify (.max (.imax a x) (.imax a y))) r diff
  | _, .imax x (.imax j k) => le l (.max (.imax x k) (.imax j k)) diff
  | _, .imax x (.max j k) => le l (Level.simplify (.max (.imax x j) (.imax x k))) diff
  | _, _ => none

private def leqRest (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .param a, .param x => some (a = x && diff ≥ 0)
  | .param _, .zero => some false
  | .zero, .param _ => some (diff ≥ 0)
  | .succ s, _ => le s r (diff - 1)
  | _, .succ s => le l s (diff + 1)
  | .max a b, _ => do
    if ← le a r diff then le b r diff else pure false
  | .param _, .max x y => do
    if ← le l x diff then pure true else le l y diff
  | .zero, .max x y => do
    if ← le l x diff then pure true else le l y diff
  | _, _ =>
    match l, r with
    | .imax a b, .imax x y =>
      if a = x && b = y && diff ≥ 0 then some true else imaxRules le l r diff
    | _, _ => imaxRules le l r diff

end

/-- `Level.leqCore` by recursion on its fuel alone. -/
def leqCore : Nat → Level → Level → Int → Option Bool
  | 0, _, _, _ => none
  | n + 1, l, r, diff =>
    if l = .zero ∧ diff ≥ 0 then some true
    else if r = .zero ∧ diff < 0 then some false
    else leqRest (leqCore n) l r diff

theorem leqCore_eq : @Level.leqCore = @leqCore := by
  funext n
  induction n with
  | zero => funext l r diff; rw [Level.leqCore, leqCore]
  | succ n ih =>
    have split : Level.byCases n = splitParam (leqCore n) := by
      funext p l r diff; rw [Level.byCases, splitParam, ih]
    have imax : Level.imaxRules n = imaxRules (leqCore n) := by
      funext l r diff
      unfold Level.imaxRules imaxRules
      rw [split, ih]
      rcases l with _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ <;>
        rcases r with _ | _ | _ | ⟨_, _ | _ | _ | _ | _⟩ | _ <;> rfl
    have rest : Level.rest n = leqRest (leqCore n) := by
      funext l r diff
      unfold Level.rest leqRest
      rw [imax, ih]
      cases l <;> cases r <;> rfl
    funext l r diff
    rw [Level.leqCore, leqCore, rest]

end VLean.EndToEnd.Prelude
