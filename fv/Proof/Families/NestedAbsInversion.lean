import Proof.Families.NestedRestoreClosures

/-!
# The public abstraction, inverted

`Abs e [fvar d ty] d k out` with `out.fvb ≤ d` is `abstractLocal d k e`; a `CloseLam` is the
iterated abstraction under `λ`s (`closeLamPub`), a `λ`-telescope over `absAllAt`. The
structure of the opened rule body (a minor applied to bound fields and shadow calls) is read
back through the abstraction (`BodyShape`), so that a restored rule's body, closed over
independently chosen locals, has the shape `restore_rule_body` consumes.
-/

set_option autoImplicit false
namespace VLean.Families.NestedAbsInversion
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
  VLean.Families.NestedRestoreClosures
open VLean.TermAdmission (OrderedBinders localDepth)

theorem abstractLocal_of_fvb (d k : Nat) : ∀ e : Expr, e.fvb ≤ d → abstractLocal d k e = e := by
  intro e
  induction e generalizing k with
  | fvar j t => intro h; simp only [Expr.fvb] at h; simp [abstractLocal, show d ≠ j by omega]
  | app a b iha ihb =>
    intro h; simp only [Expr.fvb, Nat.max_le] at h; simp [abstractLocal, iha k h.1, ihb k h.2]
  | lam a b iha ihb =>
    intro h; simp only [Expr.fvb, Nat.max_le] at h; simp [abstractLocal, iha k h.1, ihb (k+1) h.2]
  | pi a b iha ihb =>
    intro h; simp only [Expr.fvb, Nat.max_le] at h; simp [abstractLocal, iha k h.1, ihb (k+1) h.2]
  | letE t a b iht iha ihb =>
    intro h; simp only [Expr.fvb, Nat.max_le] at h
    simp [abstractLocal, iht k h.1, iha k h.2.1, ihb (k+1) h.2.2]
  | proj c i a ih => intro h; simp only [Expr.fvb] at h; simp [abstractLocal, ih k h]
  | _ => intro _; rfl

/-- **`Abs` at one local is `abstractLocal`.** -/
theorem abs_eq_abstractLocal {e : Expr} {s : List Expr} {d k : Nat} {out : Expr}
    (h : Abs e s d k out) : ∀ {ty : Expr}, s = [.fvar d ty] → out.fvb ≤ d →
      out = abstractLocal d k e := by
  induction h with
  | abs_skip e s d k scope bound => intro ty hs hb; exact (abstractLocal_of_fvb d k e bound).symm
  | abs_hit level j a s d k scope entry =>
    intro ty hs hb
    subst hs
    have hl := lookupExpr entry
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Expr.fvar.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      simp [abstractLocal]
    | succ j => simp at hl
  | abs_keep level a s d k scope =>
    intro ty hs hb
    simp only [Expr.fvb] at hb
    simp [abstractLocal, show d ≠ level by omega]
  | abs_proj c i x out s d k scope target ih =>
    intro ty hs hb
    simp only [Expr.fvb] at hb
    simp [abstractLocal, ih hs hb]
  | abs_app a b a' b' s d k scope ac bc iha ihb =>
    intro ty hs hb
    simp only [Expr.fvb, Nat.max_le] at hb
    simp [abstractLocal, iha hs hb.1, ihb hs hb.2]
  | abs_lam a b a' b' s d k scope ac bc iha ihb =>
    intro ty hs hb
    simp only [Expr.fvb, Nat.max_le] at hb
    simp [abstractLocal, iha hs hb.1, ihb hs hb.2]
  | abs_pi a b a' b' s d k scope ac bc iha ihb =>
    intro ty hs hb
    simp only [Expr.fvb, Nat.max_le] at hb
    simp [abstractLocal, iha hs hb.1, ihb hs hb.2]
  | abs_let a v b a' v' b' s d k scope ac vc bc iha ihv ihb =>
    intro ty hs hb
    simp only [Expr.fvb, Nat.max_le] at hb
    simp [abstractLocal, iha hs hb.1, ihv hs hb.2.1, ihb hs hb.2.2]

/-! ## Iterated abstraction -/

/-- Abstract a list of depths, the last first, each at the number of binders still to close. -/
def absAllAt (off : Nat) : List Nat → Expr → Expr
  | [], e => e
  | d :: ds, e => abstractLocal d (off + ds.length) (absAllAt off ds e)

/-- The binder domains abstracted at a depth, under the binders before them. -/
def absDoms (d : Nat) : Nat → List Expr → List Expr
  | _, [] => []
  | k, a :: as => abstractLocal d k a :: absDoms d (k + 1) as

theorem absDoms_length (d : Nat) : ∀ (k : Nat) (ds : List Expr), (absDoms d k ds).length = ds.length
  | _, [] => rfl
  | k, a :: as => by simp [absDoms, absDoms_length d (k + 1) as]

theorem abstractLocal_lamsOf (d : Nat) :
    ∀ (ds : List Expr) (k : Nat) (b : Expr), abstractLocal d k (lamsOf ds b) =
      lamsOf (absDoms d k ds) (abstractLocal d (k + ds.length) b)
  | [], k, b => by simp [lamsOf, absDoms]
  | a :: as, k, b => by
    have ih := abstractLocal_lamsOf d as (k + 1) b
    simp only [lamsOf, List.foldr_cons] at ih ⊢
    simp only [abstractLocal, absDoms, ih, List.length_cons, List.foldr_cons]
    rw [show k + (as.length + 1) = k + 1 + as.length by omega]

theorem abstractLocal_apps (d k : Nat) :
    ∀ (L : List Expr) (h : Expr), abstractLocal d k (apps h L) =
      apps (abstractLocal d k h) (L.map (abstractLocal d k))
  | [], h => rfl
  | a :: L, h => by
    simp only [apps, List.foldl_cons, List.map_cons] at *
    exact abstractLocal_apps d k L (.app h a)

/-- The step of the public closure: close one local under a `λ`. -/
def closeStep (e x : Expr) : Expr :=
  match x with
  | .fvar d ty => .lam ty (abstractLocal d 0 e)
  | _ => e

/-- **The public closure, as a function** (the last local first). -/
def closeLamPub (xs : List Expr) (e : Expr) : Expr := xs.reverse.foldl closeStep e

theorem closeLamPub_snoc (p : List Expr) (x e : Expr) :
    closeLamPub (p ++ [x]) e = closeLamPub p (closeStep e x) := by
  simp [closeLamPub, List.foldl_cons]

/-- **A `CloseLam` is the closure function.** -/
theorem closeLam_eq {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) :
    out = closeLamPub xs e := by
  induction h with
  | close_lam_nil e closed => rfl
  | close_lam_snoc e ty body out d p bound abstracted prev src dst ih =>
    rw [closeLamPub_snoc, ih]
    simp [closeStep, abs_eq_abstractLocal abstracted rfl bound]

/-- **The closure is a `λ`-telescope over the iterated abstraction.** -/
theorem closeLamPub_cons (x : Expr) (xs : List Expr) (e : Expr) :
    closeLamPub (x :: xs) e = closeStep (closeLamPub xs e) x := by
  simp [closeLamPub, List.foldl_append]

/-- **The closure is a `λ`-telescope over the iterated abstraction.** -/
theorem closeLamPub_eq_lamsOf :
    ∀ (xs : List Expr) (e : Expr), (∀ x ∈ xs, ∃ d A, x = .fvar d A) →
      ∃ ds : List Expr, closeLamPub xs e = lamsOf ds (absAllAt 0 (xs.map localDepth) e) ∧
        ds.length = xs.length
  | [], e, _ => ⟨[], by simp [closeLamPub, absAllAt, lamsOf]⟩
  | x :: xs, e, hf => by
    obtain ⟨d0, A0, rfl⟩ := hf x List.mem_cons_self
    obtain ⟨ds, h, hl⟩ := closeLamPub_eq_lamsOf xs e (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    refine ⟨A0 :: absDoms d0 0 ds, ?_, by simp [absDoms_length, hl]⟩
    rw [closeLamPub_cons, h]
    simp only [closeStep, abstractLocal_lamsOf, List.map_cons, absAllAt, localDepth,
      List.length_map, hl, Nat.zero_add]
    simp [lamsOf]

/-! ## Inverting one abstraction -/

theorem inv_lam {d k : Nat} {e a b : Expr} (h : abstractLocal d k e = .lam a b) :
    ∃ a₀ b₀, e = .lam a₀ b₀ ∧ abstractLocal d k a₀ = a ∧ abstractLocal d (k + 1) b₀ = b := by
  cases e <;> simp [abstractLocal] at h
  · split at h <;> simp at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem inv_app {d k : Nat} {e a b : Expr} (h : abstractLocal d k e = .app a b) :
    ∃ a₀ b₀, e = .app a₀ b₀ ∧ abstractLocal d k a₀ = a ∧ abstractLocal d k b₀ = b := by
  cases e <;> simp [abstractLocal] at h
  · split at h <;> simp at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem inv_const {d k : Nat} {e : Expr} {n : Nat} {us : List Level}
    (h : abstractLocal d k e = .const n us) : e = .const n us := by
  cases e <;> simp [abstractLocal] at h
  · split at h <;> simp at h
  · obtain ⟨rfl, rfl⟩ := h; rfl

theorem inv_bvar {d k : Nat} {e : Expr} {i : Nat} (h : abstractLocal d k e = .bvar i) :
    e = .bvar i ∨ ∃ A, e = .fvar d A ∧ i = k := by
  cases e <;> simp [abstractLocal] at h
  · exact Or.inl (by rw [h])
  · rename_i j A
    split at h
    · rename_i hd
      obtain rfl : d = j := by simpa using hd
      exact Or.inr ⟨A, rfl, (Expr.bvar.inj h).symm⟩
    · simp at h

theorem abstractLocal_nonapp {d k : Nat} {h : Expr} (hn : ∀ f a, h ≠ .app f a) :
    ∀ f a, abstractLocal d k h ≠ .app f a := by
  intro f a e
  obtain ⟨a₀, b₀, rfl, -, -⟩ := inv_app e
  exact hn _ _ rfl

theorem exists_spine : ∀ e : Expr, ∃ h args, e = apps h args ∧ ∀ f a, h ≠ .app f a := by
  intro e
  induction e with
  | app f a ihf iha =>
    obtain ⟨h, args, rfl, hn⟩ := ihf
    exact ⟨h, args ++ [a], by simp [apps, List.foldl_append], hn⟩
  | _ => exact ⟨_, [], rfl, by intro f a; simp⟩

theorem spine_apps_nonapp {h : Expr} (hn : ∀ f a, h ≠ .app f a) :
    ∀ L : List Expr, Spine (apps h L) h L := by
  have key : ∀ L : List Expr, Spine (apps h L.reverse) h L.reverse := by
    intro L
    induction L with
    | nil => exact .spine_head _ (by simpa [apps] using hn)
    | cons x L ih =>
      have := Spine.spine_app (apps h L.reverse) x h L.reverse ih
      simpa [apps, List.foldl_append] using this
  intro L
  simpa using key L.reverse

theorem apps_inj {h₁ h₂ : Expr} (n₁ : ∀ f a, h₁ ≠ .app f a) (n₂ : ∀ f a, h₂ ≠ .app f a)
    {L₁ L₂ : List Expr} (e : apps h₁ L₁ = apps h₂ L₂) : h₁ = h₂ ∧ L₁ = L₂ :=
  spine_unique (spine_apps_nonapp n₁ L₁) (e ▸ spine_apps_nonapp n₂ L₂)

/-- **An abstracted spine reads back as a spine of the same head shape.** -/
theorem inv_apps {d k : Nat} {e h : Expr} {L : List Expr} (hn : ∀ f a, h ≠ .app f a)
    (heq : abstractLocal d k e = apps h L) :
    ∃ h₀ L₀, e = apps h₀ L₀ ∧ (∀ f a, h₀ ≠ .app f a) ∧ abstractLocal d k h₀ = h ∧
      L₀.map (abstractLocal d k) = L := by
  obtain ⟨h₀, L₀, rfl, hn₀⟩ := exists_spine e
  rw [abstractLocal_apps] at heq
  obtain ⟨h1, h2⟩ := apps_inj (abstractLocal_nonapp hn₀) hn heq
  exact ⟨h₀, L₀, rfl, hn₀, h1, h2⟩

end VLean.Families.NestedAbsInversion
