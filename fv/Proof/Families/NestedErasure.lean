import ConLeche.Kernel.Inductives.GenRec

/- Structural annotation-erasure facts for public eliminator generation. -/
set_option autoImplicit false
namespace VLean.Families.NestedGeneratedRule

/-- The annotation erasure of the generators' comparisons. -/
abbrev ER (e : ConLeche.Expr) : ConLeche.Expr := e.eraseFVarTys

theorem er_mkAppN : ∀ (as : List ConLeche.Expr) (f : ConLeche.Expr),
    ER (ConLeche.Expr.mkAppN f as) = ConLeche.Expr.mkAppN (ER f) (as.map ER)
  | [], f => rfl
  | a :: as, f => by
    simp only [ConLeche.Expr.mkAppN, List.map_cons]
    rw [er_mkAppN as (.app f a)]
    rfl

theorem er_abstract1 : ∀ (e : ConLeche.Expr) (d k : Nat),
    ER (e.abstract1 d k) = (ER e).abstract1 d k := by
  intro e
  induction e with
  | bvar i => intro d k; rfl
  | fvar i t =>
    intro d k
    by_cases h : i = d <;>
      simp [ER, h, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.abstract1]
  | sort u => intro d k; rfl
  | const m us => intro d k; rfl
  | lit l => intro d k; rfl
  | app f a ihf iha =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v b iht ihv ihb =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    intro d k
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.abstract1] at ih ⊢
    rw [ih]

theorem er_closeLams : ∀ (ds : List ConLeche.Expr) (i : Nat) (b : ConLeche.Expr),
    ER (ConLeche.closeLams ds i b) = ConLeche.closeLams (ds.map ER) i (ER b)
  | [], i, b => rfl
  | d :: ds, i, b => by
    simp only [ConLeche.closeLams, List.map_cons]
    have ih := er_closeLams ds (i + 1) b
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [← ih]
    have := er_abstract1 (ConLeche.closeLams ds (i + 1) b) i 0
    simp only [ER, ConLeche.Expr.eraseFVarTys] at this
    rw [this]

theorem er_of_closed : ∀ (e : ConLeche.Expr), e.hasFvar = false → ER e = e := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | fvar i t => intro h; simp [ConLeche.Expr.hasFvar] at h
  | sort u => intro _; rfl
  | const m us => intro _; rfl
  | lit l => intro _; rfl
  | app f a ihf iha =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ihf iha ⊢
    rw [ihf h.1, iha h.2]
  | lam t b iht ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht h.1, ihb h.2]
  | forallE t b iht ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    intro h
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihv ihb ⊢
    rw [iht h.1.1, ihv h.1.2, ihb h.2]
  | proj sn i e ih =>
    intro h
    simp only [ConLeche.Expr.hasFvar] at h
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [ih h]

end VLean.Families.NestedGeneratedRule
