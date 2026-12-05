import ConLeche.Kernel.Inductives.Positivity

set_option autoImplicit false
namespace VLean.Core.Families

/-! Free-variable mentions under the whole-application replacement of
`NestedRestorationValue`. `e.nestOcc [] lo hi` is the actual con-leche test
for a free variable at a level in `[lo, hi)`; with the empty name list it
ignores constants. For a range avoiding the parameter variables
`b, …, b+p-1`, replacing whole applications at those parameters by images
that mention no variable in the range changes no mention in the range. -/

/-- A whole application at the parameter variables mentions no variable of
a range that avoids them. -/
theorem phAppRangeClear (b lo hi : Nat) :
    ∀ (p : Nat) (e : ConLeche.Expr) {c : ConLeche.Name} {us : List ConLeche.Level},
      e.phApp? b p = some (c,us) → (∀ i, i < p → ¬ (lo ≤ b + i ∧ b + i < hi)) →
      e.nestOcc [] lo hi = false := by
  intro p
  induction p with
  | zero =>
    intro e c us hit _
    cases e <;> simp [ConLeche.Expr.phApp?] at hit
    rfl
  | succ p ih =>
    intro e c us hit outside
    cases e with
    | app f x =>
      cases x with
      | fvar j ty =>
        simp only [ConLeche.Expr.phApp?] at hit
        by_cases hj : j = b + p
        · rw [ite_eq_left hj] at hit
          have rest := ih f hit (fun i lt => outside i (by omega))
          have here := outside p (by omega)
          subst hj
          simp only [ConLeche.Expr.nestOcc,rest,Bool.false_or,decide_eq_false_iff_not]
          exact here
        · rw [ite_eq_right hj] at hit; exact nomatch hit
      | _ => simp [ConLeche.Expr.phApp?] at hit
    | _ => simp [ConLeche.Expr.phApp?] at hit

/-- Replacement preserves every mention of a range avoiding the parameter
variables, when no image mentions that range. -/
theorem replaceAppsRange (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (b p lo hi : Nat) (outside : ∀ i, i < p → ¬ (lo ≤ b + i ∧ b + i < hi))
    (images : ∀ c us h, sub c us = some h → h.nestOcc [] lo hi = false) :
    ∀ e : ConLeche.Expr, (e.replaceApps sub b p).nestOcc [] lo hi = e.nestOcc [] lo hi := by
  have hole : ∀ (e h : ConLeche.Expr), e.appHole? sub b p = some h → h.nestOcc [] lo hi = false ∧ e.nestOcc [] lo hi = false := by
    intro e h hit
    simp only [ConLeche.Expr.appHole?,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨c,us⟩,hp,image⟩ := hit
    exact ⟨images c us h image,phAppRangeClear b lo hi p e hp outside⟩
  intro e
  induction e with
  | app a x ia ix =>
    rw [ConLeche.Expr.replaceApps]
    cases hh : (ConLeche.Expr.app a x).appHole? sub b p with
    | none => simp only [Option.getD_none,ConLeche.Expr.nestOcc,ia,ix]
    | some h =>
      obtain ⟨hc,ec⟩ := hole _ h hh
      rw [Option.getD_some,hc,ec]
  | const c us =>
    rw [ConLeche.Expr.replaceApps]
    cases hh : (ConLeche.Expr.const c us).appHole? sub b p with
    | none => rfl
    | some h =>
      obtain ⟨hc,ec⟩ := hole _ h hh
      rw [Option.getD_some,hc,ec]
  | lam t body it ib => simp only [ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc,it,ib]
  | forallE t body it ib => simp only [ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc,it,ib]
  | letE t v body it iv ib => simp only [ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc,it,iv,ib]
  | proj s i x ix => simp only [ConLeche.Expr.replaceApps,ConLeche.Expr.nestOcc,ix]
  | bvar | fvar | sort | lit => rfl

/-- In particular a single non-parameter variable `d` is mentioned after the
replacement exactly when it was mentioned before, provided no image mentions
it. -/
theorem replaceAppsMentions (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (b p d : Nat) (nonParameter : ¬ (b ≤ d ∧ d < b + p))
    (images : ∀ c us h, sub c us = some h → h.nestOcc [] d (d+1) = false)
    (e : ConLeche.Expr) :
    (e.replaceApps sub b p).nestOcc [] d (d+1) = e.nestOcc [] d (d+1) :=
  replaceAppsRange sub b p d (d+1) (fun i lt h => nonParameter ⟨by omega,by omega⟩) images e

end VLean.Core.Families
