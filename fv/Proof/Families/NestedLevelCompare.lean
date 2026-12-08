import ConLeche.Verify.Knot
import ConLeche.Verify.Level
import ConLeche.Kernel.Inductives.IotaRead

/-!
# Definitional equality of terms that differ only at their sorts' levels

`isDefEqCore` answers `true` on two sorts whose levels `Level.isEquiv` decides equal
(`isDefEqCore_sort`), and on two `∀`-telescopes whose parts are so related (`isDefEqCore_skel`),
by the syntactic fast path of `quickDefEq` alone: no unfolding, no inference, and no
environment premise. The relation is `Skel`: the same term, two sorts at equivalent levels, or two
`∀`s with `Skel` domains and bodies. It is decidable (`skelCheck`) and stable under bulk
instantiation, which is what `defeqBinders` does to the parts it compares.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLevelCompare
open ConLeche

/-! ## The sort case -/

section Quick

variable (mode : CheckMode) (r : CoreFns) (d : Nat)

theorem quickDefEq_sort {u v : Level} (h : Level.isEquiv u v = some true) :
    quickDefEq mode r d (.sort u) (.sort v) = .ok (some true) := by
  by_cases hb : ((Expr.sort u) == (Expr.sort v)) = true
  · simp [quickDefEq, hb, pure, Except.pure]
  · simp [quickDefEq, hb, liftFueled, h, pure, Except.pure, bind, Except.bind]

end Quick

theorem ctorTarget_sort (env : Env) (u : Level) : ctorTarget env (.sort u) = none := by
  simp [ctorTarget, Expr.hasFvar, Expr.getAppFn]

theorem ctorTarget_forallE (env : Env) (a b : Expr) : ctorTarget env (.forallE a b) = none := by
  simp only [ctorTarget, Expr.getAppFn]
  split <;> simp

theorem ctorTargetFor_sort (env : Env) (eager : Bool) (o : Expr) (u : Level) :
    ctorTargetFor env eager o (.sort u) = none := by
  unfold ctorTargetFor
  split <;> simp [ctorTarget_sort]

theorem ctorTargetFor_forallE (env : Env) (eager : Bool) (o a b : Expr) :
    ctorTargetFor env eager o (.forallE a b) = none := by
  unfold ctorTargetFor
  split <;> simp [ctorTarget_forallE]

/-- **Two sorts at equivalent levels are definitionally equal.** -/
theorem isDefEqCore_sort (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) {u v : Level}
    (h : Level.isEquiv u v = some true) :
    isDefEqCore mode eager env d (.sort u) (.sort v) = .ok true := by
  rw [isDefEqCore_unfold]
  by_cases hb : ((Expr.sort u) == (Expr.sort v)) = true
  · simp [defeqBody, hb, pure, Except.pure]
  · simp only [defeqBody, hb, ctorTargetFor_sort]
    simp [defeqLazy, quickDefEq_sort mode _ d h, pure, Except.pure, bind, Except.bind]


/-! ## The relation and its bulk instantiation -/

/-- **Terms related at their sorts' levels only**, with the derivation's weight: the same term, two
sorts at equivalent levels, or two `∀`s with related domains and bodies. -/
inductive Skel : Nat → Expr → Expr → Prop
  | refl (a : Expr) : Skel 0 a a
  | sort {u v : Level} : Level.isEquiv u v = some true → Skel 0 (.sort u) (.sort v)
  | pi {n m : Nat} {t t' b b' : Expr} :
      Skel n t t' → Skel m b b' → Skel (n + m + 1) (.forallE t b) (.forallE t' b')

theorem Skel.inst {n : Nat} {a b : Expr} (h : Skel n a b) (vs : List Expr) :
    ∀ k : Nat, Skel n (a.instantiateList vs k) (b.instantiateList vs k) := by
  induction h with
  | refl a => intro k; exact .refl _
  | sort h => intro k; simpa [Expr.instantiateList] using Skel.sort h
  | pi _ _ ih1 ih2 =>
    intro k
    simpa [Expr.instantiateList] using Skel.pi (ih1 k) (ih2 (k + 1))

/-- The decidable form of `Skel`. -/
def skelCheck (a b : Expr) : Bool :=
  a == b ||
  match a, b with
  | .sort u, .sort v => Level.isEquiv u v == some true
  | .forallE t x, .forallE t' x' => skelCheck t t' && skelCheck x x'
  | _, _ => false

theorem skelCheck_skel : ∀ (a b : Expr), skelCheck a b = true → ∃ n, Skel n a b
  | a, b, h => by
    unfold skelCheck at h
    by_cases hab : (a == b) = true
    · rw [beq_iff_eq] at hab
      subst hab
      exact ⟨0, .refl _⟩
    · simp only [hab, Bool.false_or] at h
      cases a <;> cases b <;> simp at h
      · exact ⟨0, .sort h⟩
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨n, hn⟩ := skelCheck_skel _ _ h1
        obtain ⟨m, hm⟩ := skelCheck_skel _ _ h2
        exact ⟨_, .pi hn hm⟩

/-! ## The binder telescope -/

section Binders

variable (mode : CheckMode) (r : CoreFns) (N : Nat)

theorem defeqDomain_skel
    (ih : ∀ m < N, ∀ a b, Skel m a b → ∀ d, r.defeq d a b = .ok true)
    (depth : Nat) (fvs : List Expr) {h : Nat} {ty₁ ty₂ : Expr} (hN : h < N) (hs : Skel h ty₁ ty₂) :
    defeqDomain r depth fvs ty₁ ty₂ (ty₂.instantiateList fvs) = .ok true := by
  unfold defeqDomain
  by_cases hb : (ty₁ == ty₂) = true
  · simp [hb, pure, Except.pure]
  · simp only [hb]
    exact ih h hN _ _ (hs.inst fvs 0) depth

theorem defeqBindersInner_skel
    (ih : ∀ m < N, ∀ a b, Skel m a b → ∀ d, r.defeq d a b = .ok true)
    (depth : Nat) {h : Nat} {x y : Expr} (hN : h < N) (hs : Skel h x y) :
    defeqBindersInner mode r false depth x y = .ok true := by
  unfold defeqBindersInner
  have := ih h hN x y hs (depth + 1)
  simp [this, pure, Except.pure, bind, Except.bind]

/-- **The `∀`-telescope loop answers `true` on related parts.** The premise `ih` is the comparison
the loop makes on its opened parts, at the weights below `N`. -/
theorem defeqBinders_skel
    (ih : ∀ m < N, ∀ a b, Skel m a b → ∀ d, r.defeq d a b = .ok true) :
    ∀ (b₁ : Expr) (fuel depth : Nat) (fvs : List Expr) (h₁ h₂ : Nat) (ty₁ ty₂ b₂ : Expr),
      h₁ < N → h₂ < N → Skel h₁ ty₁ ty₂ → Skel h₂ b₁ b₂ →
      defeqBinders mode r false fuel depth fvs ty₁ b₁ ty₂ b₂ = .ok true := by
  intro b₁
  induction b₁ with
  | forallE t x ih1 ih2 =>
    intro fuel depth fvs h₁ h₂ ty₁ ty₂ b₂ hN1 hN2 hs1 hs2
    have hdom := defeqDomain_skel r N ih depth fvs hN1 hs1
    have key : ∀ t' x', Skel h₂ (.forallE t x) (.forallE t' x') →
        defeqBinders mode r false fuel depth fvs ty₁ (.forallE t x) ty₂ (.forallE t' x') = .ok true := by
      intro t' x' hs
      cases fuel with
      | zero =>
        unfold defeqBinders
        simp only [hdom, bind, Except.bind, pure, Except.pure]
        exact defeqBindersInner_skel mode r N ih depth hN2 (hs.inst _ 0)
      | succ fuel =>
        unfold defeqBinders
        simp only [hdom, bind, Except.bind, pure, Except.pure, Expr.binderPair?]
        generalize ty₂.instantiateList fvs = dom₂
        cases hs with
        | refl _ =>
          exact ih2 fuel (depth + 1) _ 0 0 t t x (by omega) (by omega) (.refl _) (.refl _)
        | pi hn hm =>
          exact ih2 fuel (depth + 1) _ _ _ t _ _ (by omega) (by omega) hn hm
    cases hs2 with
    | refl _ => exact key _ _ (.refl _)
    | pi hn hm => exact key _ _ (.pi hn hm)
  | _ =>
    intro fuel depth fvs h₁ h₂ ty₁ ty₂ b₂ hN1 hN2 hs1 hs2
    have hdom := defeqDomain_skel r N ih depth fvs hN1 hs1
    unfold defeqBinders
    simp only [hdom, bind, Except.bind, pure, Except.pure, Expr.binderPair?]
    exact defeqBindersInner_skel mode r N ih depth hN2 (hs2.inst _ 0)

end Binders

/-! ## The comparison -/

theorem isDefEqCore_refl (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    isDefEqCore mode eager env d e e = .ok true := by
  rw [isDefEqCore_unfold]
  simp [defeqBody, pure, Except.pure]

/-- **Terms related at their sorts' levels only are definitionally equal**: the comparison answers
`true` by the syntactic fast path and the binder-telescope congruence, whatever the environment. -/
theorem isDefEqCore_skel (mode : CheckMode) (eager : Bool) (env : Env) :
    ∀ (N : Nat) (a b : Expr), Skel N a b → ∀ d, isDefEqCore mode eager env d a b = .ok true := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N IH =>
    intro a b hs d
    cases hs with
    | refl _ => exact isDefEqCore_refl mode eager env d _
    | sort h => exact isDefEqCore_sort mode eager env d h
    | @pi n m t t' x x' hn hm =>
      rw [isDefEqCore_unfold]
      by_cases hb : ((Expr.forallE t x) == (Expr.forallE t' x')) = true
      · simp [defeqBody, hb, pure, Except.pure]
      · have hd := defeqBinders_skel mode (pureFns mode eager env) (n + m + 1)
          (fun m' hm' a b h d => IH m' hm' a b h d) x bindersFuel d [] n m t t' x'
          (by omega) (by omega) hn hm
        simp only [defeqBody, hb, ctorTargetFor_forallE]
        simp [defeqLazy, quickDefEq, hb, hd, pure, Except.pure, bind, Except.bind]

/-- The decidable form: two terms `skelCheck` relates are definitionally equal. -/
theorem isDefEqCore_skelCheck (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) {a b : Expr}
    (h : skelCheck a b = true) : isDefEqCore mode eager env d a b = .ok true := by
  obtain ⟨n, hn⟩ := skelCheck_skel a b h
  exact isDefEqCore_skel mode eager env n a b hn d

/-- The related terms are among `Expr.lvlEq`'s. -/
theorem skelCheck_lvlEq : ∀ (a b : Expr), skelCheck a b = true → Expr.lvlEq a b = true
  | a, b, h => by
    unfold skelCheck at h
    unfold Expr.lvlEq
    by_cases hab : (a == b) = true
    · simp [hab]
    · simp only [hab, Bool.false_or] at h ⊢
      cases a <;> cases b <;> simp at h ⊢
      · exact h
      · exact ⟨skelCheck_lvlEq _ _ h.1, skelCheck_lvlEq _ _ h.2⟩

/-- **The failing example.** `Sort (max (max (u+1) (v+1)) (max u v + 1))` against
`Sort (max u v + 1)`: the levels are syntactically different and `Level.isEquiv` decides them equal. -/
theorem isEquiv_example (u v : Name) :
    Level.isEquiv (.max (.max (.succ (.param u)) (.succ (.param v))) (.succ (.max (.param u) (.param v))))
      (.succ (.max (.param u) (.param v))) = some true := by
  simp [Level.isEquiv, Level.simplify, Level.leq, Level.leqCore, Level.defaultFuel, Level.rest,
    Level.combining]

/-- The sort example, compared by the checker. -/
theorem defeq_sort_example (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (u v : Name) :
    isDefEqCore mode eager env d
      (.sort (.max (.max (.succ (.param u)) (.succ (.param v))) (.succ (.max (.param u) (.param v)))))
      (.sort (.succ (.max (.param u) (.param v)))) = .ok true :=
  isDefEqCore_sort mode eager env d (isEquiv_example u v)

/-- A `Π` over such sorts, compared by the checker: the domains differ at their levels. -/
theorem defeq_pi_example (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (u v : Name)
    (cod : Expr) :
    isDefEqCore mode eager env d
      (.forallE (.sort (.max (.max (.succ (.param u)) (.succ (.param v)))
        (.succ (.max (.param u) (.param v))))) cod)
      (.forallE (.sort (.succ (.max (.param u) (.param v)))) cod) = .ok true :=
  isDefEqCore_skel mode eager env _ _ _
    (.pi (.sort (isEquiv_example u v)) (.refl _)) d

end VLean.FamilySoundness.NestedLevelCompare
