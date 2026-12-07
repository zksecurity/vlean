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
open VLean.Families.NestedGeneratedRule (PubCall)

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

/-! ## Shapes through the abstraction -/

theorem inv_lamsOf (d : Nat) :
    ∀ (dsl : List Expr) {k : Nat} {c Y : Expr}, abstractLocal d k c = lamsOf dsl Y →
      ∃ dsl₀ Y₀, c = lamsOf dsl₀ Y₀ ∧ dsl₀.length = dsl.length ∧
        abstractLocal d (k + dsl.length) Y₀ = Y
  | [], k, c, Y, h => ⟨[], c, rfl, rfl, by simpa [lamsOf] using h⟩
  | a :: as, k, c, Y, h => by
    obtain ⟨a₀, b₀, rfl, -, hb⟩ := inv_lam (by simpa [lamsOf] using h)
    obtain ⟨dsl₀, Y₀, rfl, hl, hy⟩ := inv_lamsOf d as hb
    refine ⟨a₀ :: dsl₀, Y₀, rfl, by simp [hl], ?_⟩
    simpa [show k + (as.length + 1) = k + 1 + as.length by omega] using hy

theorem inv_absAllAt :
    ∀ (ds : List Nat) {off : Nat} {e : Expr} {dsl : List Expr} {Y : Expr},
      absAllAt off ds e = lamsOf dsl Y →
      ∃ dsl₀ Y₀, e = lamsOf dsl₀ Y₀ ∧ dsl₀.length = dsl.length ∧
        absAllAt (off + dsl.length) ds Y₀ = Y
  | [], off, e, dsl, Y, h => ⟨dsl, Y, h, rfl, rfl⟩
  | d :: ds, off, e, dsl, Y, h => by
    obtain ⟨dsl₁, Y₁, h1, hl1, hy1⟩ := inv_lamsOf d dsl (by simpa [absAllAt] using h)
    obtain ⟨dsl₀, Y₀, rfl, hl0, hy0⟩ := inv_absAllAt ds h1
    refine ⟨dsl₀, Y₀, rfl, by omega, ?_⟩
    simp only [absAllAt]
    have hl1' : dsl₁.length = dsl.length := hl1
    rw [← hl1', hy0]
    rw [← hl1'] at hy1
    rw [show off + dsl₁.length + ds.length = off + ds.length + dsl₁.length by omega]
    exact hy1

/-- A shadow call's applied form. -/
def AppShape (rec : Nat) (us : List Level) (e : Expr) : Prop :=
  ∃ pre idx X, e = .app (apps (apps (.const rec us) pre) idx) X

theorem apps_apps (h : Expr) (a b : List Expr) : apps (apps h a) b = apps h (a ++ b) := by
  simp [apps, List.foldl_append]

theorem AppShape.abstract {rec : Nat} {us : List Level} {e : Expr} (h : AppShape rec us e)
    (d k : Nat) : AppShape rec us (abstractLocal d k e) := by
  obtain ⟨pre, idx, X, rfl⟩ := h
  refine ⟨pre.map (abstractLocal d k), idx.map (abstractLocal d k), abstractLocal d k X, ?_⟩
  simp [abstractLocal, abstractLocal_apps]

theorem AppShape.of_abstract {rec : Nat} {us : List Level} {e : Expr} {d k : Nat}
    (h : AppShape rec us (abstractLocal d k e)) : AppShape rec us e := by
  obtain ⟨pre, idx, X, hx⟩ := h
  obtain ⟨a₀, b₀, rfl, ha, -⟩ := inv_app hx
  rw [apps_apps] at ha
  obtain ⟨h₀, L₀, rfl, hn₀, hh, hL⟩ := inv_apps (by intro f a; simp) ha
  have hc := inv_const hh
  subst hc
  obtain ⟨pre₀, idx₀, hsplit, hp, hi⟩ := List.map_eq_append_iff.mp hL
  subst hsplit
  exact ⟨pre₀, idx₀, b₀, by simp [apps_apps]⟩

theorem CallShape.abstract {r : Restoration} {c : Expr} (h : CallShape r c) (d k : Nat) :
    CallShape r (abstractLocal d k c) := by
  obtain ⟨rec, us, dsl, pre, idx, X, rfl, hi, hk⟩ := h
  refine ⟨rec, us, absDoms d k dsl, pre.map (abstractLocal d (k + dsl.length)),
    idx.map (abstractLocal d (k + dsl.length)), abstractLocal d (k + dsl.length) X, ?_, hi, hk⟩
  simp [abstractLocal_lamsOf, abstractLocal, abstractLocal_apps]

theorem CallShape.of_abstract {r : Restoration} {c : Expr} {d k : Nat}
    (h : CallShape r (abstractLocal d k c)) : CallShape r c := by
  obtain ⟨rec, us, dsl, pre, idx, X, hc, hi, hk⟩ := h
  obtain ⟨dsl₀, Y₀, rfl, hl, hy⟩ := inv_lamsOf d dsl hc
  have : AppShape rec us (abstractLocal d (k + dsl.length) Y₀) := ⟨pre, idx, X, hy ▸ rfl⟩
  obtain ⟨pre₀, idx₀, X₀, rfl⟩ := this.of_abstract
  exact ⟨rec, us, dsl₀, pre₀, idx₀, X₀, rfl, hi, hk⟩

/-- **The body of a closed rule**: the minor applied to bound fields and shadow calls. -/
def BodyShape (r : Restoration) (N : Nat) (Z : Expr) : Prop :=
  ∃ (m : Nat) (F C : List Expr), m < N ∧ (∀ f ∈ F, ∃ i, i < N ∧ f = .bvar i) ∧
    (∀ c ∈ C, CallShape r c) ∧ Z = apps (apps (.bvar m) F) C

theorem BodyShape.abstract {r : Restoration} {N : Nat} {Z : Expr} (h : BodyShape r N Z)
    (d k : Nat) : BodyShape r N (abstractLocal d k Z) := by
  obtain ⟨m, F, C, hm, hF, hC, rfl⟩ := h
  refine ⟨m, F, C.map (abstractLocal d k), hm, hF, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.mp hc
    exact CallShape.abstract (hC c₀ h₀) d k
  · have hFm : F.map (abstractLocal d k) = F := by
      calc F.map (abstractLocal d k) = F.map id := by
            refine List.map_congr_left fun f hf => ?_
            obtain ⟨i, -, rfl⟩ := hF f hf
            simp [abstractLocal]
        _ = F := List.map_id _
    rw [abstractLocal_apps, abstractLocal_apps]
    simp [abstractLocal, hFm]

theorem BodyShape.of_abstract {r : Restoration} {N : Nat} {d k : Nat} (hk : N ≤ k) {e : Expr}
    (h : BodyShape r N (abstractLocal d k e)) : BodyShape r N e := by
  obtain ⟨m, F, C, hm, hF, hC, heq⟩ := h
  rw [apps_apps] at heq
  obtain ⟨h₀, L₀, rfl, hn₀, hh, hL⟩ := inv_apps (by intro f a; simp) heq
  have hh₀ : h₀ = .bvar m := by
    rcases inv_bvar hh with h | ⟨A, -, hmk⟩
    · exact h
    · omega
  subst hh₀
  obtain ⟨F₀, C₀, hsplit, hFm, hCm⟩ := List.map_eq_append_iff.mp hL
  subst hsplit
  refine ⟨m, F₀, C₀, hm, ?_, ?_, by simp [apps_apps]⟩
  · intro f hf
    have : abstractLocal d k f ∈ F := hFm ▸ List.mem_map_of_mem hf
    obtain ⟨i, hi, hfi⟩ := hF _ this
    rcases inv_bvar hfi with h | ⟨A, -, hik⟩
    · exact ⟨i, hi, h⟩
    · omega
  · intro c hc
    have : abstractLocal d k c ∈ C := hCm ▸ List.mem_map_of_mem hc
    exact CallShape.of_abstract (hC _ this)

theorem BodyShape.abstractAll {r : Restoration} {N : Nat} (ds : List Nat) (off : Nat) {Z : Expr}
    (h : BodyShape r N Z) : BodyShape r N (_root_.VLean.Families.NestedAbsInversion.absAllAt off ds Z) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact BodyShape.abstract ih d _

theorem BodyShape.of_abstractAll {r : Restoration} {N : Nat} (ds : List Nat) {off : Nat}
    (hoff : N ≤ off) {e : Expr} (h : BodyShape r N (absAllAt off ds e)) : BodyShape r N e := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact ih (BodyShape.of_abstract (by omega) h)

/-! ## The body of the fold rule, abstracted over `rest` -/

theorem absAllAt_fresh {d : Nat} {ty : Expr} :
    ∀ (ds : List Nat) (off : Nat), d ∉ ds → absAllAt off ds (.fvar d ty) = .fvar d ty
  | [], off, _ => rfl
  | d₀ :: ds, off, h => by
    have h1 : d₀ ≠ d := fun e => h (e ▸ List.mem_cons_self)
    have h2 : d ∉ ds := fun e => h (List.mem_cons_of_mem _ e)
    simp [absAllAt, absAllAt_fresh ds off h2, abstractLocal, h1]

/-- A listed local abstracts to a bound variable below the number of binders. -/
theorem absAllAt_mem {d : Nat} {ty : Expr} :
    ∀ (ds : List Nat) (off : Nat), ds.Nodup → d ∈ ds →
      ∃ m, m < off + ds.length ∧ absAllAt off ds (.fvar d ty) = .bvar m
  | [], off, _, h => absurd h (by simp)
  | d₀ :: ds, off, nd, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · have hn : d ∉ ds := (List.nodup_cons.mp nd).1
      exact ⟨off + ds.length, by simp, by simp [absAllAt, absAllAt_fresh ds off hn, abstractLocal]⟩
    · obtain ⟨m, hlt, hm'⟩ := absAllAt_mem (ty := ty) ds off (List.nodup_cons.mp nd).2 hm
      exact ⟨m, by simp; omega, by simp [absAllAt, hm', abstractLocal]⟩

theorem absAllAt_apps :
    ∀ (ds : List Nat) (off : Nat) (L : List Expr) (h : Expr),
      absAllAt off ds (apps h L) = apps (absAllAt off ds h) (L.map (absAllAt off ds))
  | [], off, L, h => by simp [absAllAt]
  | d :: ds, off, L, h => by
    simp only [absAllAt, absAllAt_apps ds off L h, abstractLocal_apps, List.map_map]
    rfl

theorem CallShape.abstractAll {r : Restoration} {c : Expr} (h : CallShape r c) (ds : List Nat)
    (off : Nat) : CallShape r (absAllAt off ds c) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact CallShape.abstract ih d _

theorem AppShape.abstractAll {rec : Nat} {us : List Level} {e : Expr} (h : AppShape rec us e)
    (ds : List Nat) (off : Nat) : AppShape rec us (absAllAt off ds e) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact AppShape.abstract ih d _

theorem closeLam_fvars {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) :
    ∀ x ∈ xs, ∃ d A, x = .fvar d A := by
  induction h with
  | close_lam_nil => intro x hx; simp at hx
  | close_lam_snoc e ty body out d p _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · obtain rfl := List.mem_singleton.mp hx; exact ⟨d, ty, rfl⟩

/-- **A closed shadow call has the shape `restore_call` restores.** -/
theorem callShape_of_closeLam {r : Restoration} {rec : Nat} {us : List Level}
    {pre idx : List Expr} {X call : Expr} {args : List Expr}
    (hc : CloseLam Abs (.app (apps (apps (.const rec us) pre) idx) X) args call)
    (hi : rec ∉ r.auxSlots) (hk : rec ∈ r.aliases.map Prod.fst) : CallShape r call := by
  obtain ⟨dsl, hd, -⟩ := closeLamPub_eq_lamsOf args _ (closeLam_fvars hc)
  have hs : AppShape rec us (absAllAt 0 (args.map localDepth)
      (.app (apps (apps (.const rec us) pre) idx) X)) :=
    AppShape.abstractAll ⟨pre, idx, X, rfl⟩ _ _
  obtain ⟨pre', idx', X', hx⟩ := hs
  exact ⟨rec, us, dsl, pre', idx', X', by rw [closeLam_eq hc, hd, hx], hi, hk⟩

/-- **The fold body, abstracted over `rest`, has the body shape.** -/
theorem foldBody_shape {r : Restoration} {minor : Expr} {fields calls : List Expr}
    {rest : List Expr} (hrest : ∀ x ∈ rest, ∃ d A, x = .fvar d A)
    (nd : (rest.map localDepth).Nodup) (hm : minor ∈ rest) (hfs : ∀ f ∈ fields, f ∈ rest)
    (hc : ∀ c ∈ calls, CallShape r c) :
    BodyShape r rest.length (absAllAt 0 (rest.map localDepth) (apps (apps minor fields) calls)) := by
  obtain ⟨dm, Am, rfl⟩ := hrest minor hm
  obtain ⟨m, hmlt, hmeq⟩ := absAllAt_mem (d := dm) (ty := Am) (rest.map localDepth) 0 nd
    (List.mem_map.mpr ⟨_, hm, rfl⟩)
  have hF : ∀ f ∈ fields, ∃ i, i < rest.length ∧ absAllAt 0 (rest.map localDepth) f = .bvar i := by
    intro f hf
    obtain ⟨d, A, rfl⟩ := hrest f (hfs f hf)
    obtain ⟨i, hi, he⟩ := absAllAt_mem (d := d) (ty := A) (rest.map localDepth) 0 nd
      (List.mem_map.mpr ⟨_, hfs _ hf, rfl⟩)
    exact ⟨i, by simpa using hi, he⟩
  refine ⟨m, fields.map (absAllAt 0 (rest.map localDepth)),
    calls.map (absAllAt 0 (rest.map localDepth)), by simpa using hmlt, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨f₀, h₀, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, hi, he⟩ := hF f₀ h₀
    exact ⟨i, hi, he⟩
  · intro c hc'
    obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.mp hc'
    exact CallShape.abstractAll (hc c₀ h₀) _ _
  · rw [absAllAt_apps, absAllAt_apps, hmeq]

/-! ## Transfer to the restoration's own locals -/

theorem lamsOf_inj : ∀ {ds ds' : List Expr} {b b' : Expr}, lamsOf ds b = lamsOf ds' b' →
    ds.length = ds'.length → ds = ds' ∧ b = b'
  | [], [], b, b', h, _ => ⟨rfl, by simpa [lamsOf] using h⟩
  | a :: as, a' :: as', b, b', h, hl => by
    simp only [lamsOf, List.foldr_cons, Expr.lam.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, rfl⟩ := lamsOf_inj (by simpa [lamsOf] using h2) (by simpa using hl)
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl

theorem absAllAt_lamsOf :
    ∀ (ds : List Nat) (off : Nat) (dsl : List Expr) (b : Expr),
      ∃ dsl' : List Expr, dsl'.length = dsl.length ∧
        absAllAt off ds (lamsOf dsl b) = lamsOf dsl' (absAllAt (off + dsl.length) ds b)
  | [], off, dsl, b => ⟨dsl, rfl, rfl⟩
  | d :: ds, off, dsl, b => by
    obtain ⟨dsl₁, hl, h⟩ := absAllAt_lamsOf ds off dsl b
    refine ⟨absDoms d (off + ds.length) dsl₁, by simp [absDoms_length, hl], ?_⟩
    simp only [absAllAt, h, abstractLocal_lamsOf, hl]
    rw [show off + ds.length + dsl.length = off + dsl.length + ds.length by omega]

/-- **The restored rule's body has the shape `restore_rule_body` consumes.** The fold's rule
`k` closes `B = (minor fields calls)` over `P ++ rest`; the restoration closes its own `body`
over `params`, of the same count as `P`. Closing `B` over `rest` gives a `λ`-telescope over
`BodyShape`, the closed rule `k` is the closure of that over `P`, and the same `k` is the closure
of `body` over `params`; reading the abstraction back through the `params` gives `body` the same
shape. No equality of `params` and `P` is used. -/
theorem restoredRule_body_shape {r : Restoration} {B k body minor : Expr}
    {fields calls P rest params : List Expr} (hB : B = apps (apps minor fields) calls)
    (hfold : CloseLam Abs B (P ++ rest) k) (hres : CloseLam Abs body params k)
    (nd : (rest.map localDepth).Nodup) (hm : minor ∈ rest) (hfs : ∀ f ∈ fields, f ∈ rest)
    (hc : ∀ c ∈ calls, CallShape r c) (hlen : params.length = P.length) :
    ∃ (ds : List Expr) (m : Nat) (F C : List Expr), body = lamsOf ds (apps (apps (.bvar m) F) C) ∧
      ds.length = rest.length ∧ m < rest.length ∧ (∀ f ∈ F, ∃ i, i < rest.length ∧ f = .bvar i) ∧
      ∀ c ∈ C, CallShape r c := by
  obtain ⟨mid, h₁, h₂⟩ := closeLam_split hfold
  have fvRest := closeLam_fvars h₁
  have fvP := closeLam_fvars h₂
  have fvParams := closeLam_fvars hres
  have shape : BodyShape r rest.length (absAllAt 0 (rest.map localDepth) B) :=
    hB ▸ foldBody_shape fvRest nd hm hfs hc
  obtain ⟨dsM, hM, hMl⟩ := closeLamPub_eq_lamsOf rest B fvRest
  rw [← closeLam_eq h₁] at hM
  obtain ⟨dsP, hP, hPl⟩ := closeLamPub_eq_lamsOf P mid fvP
  obtain ⟨dsA, hA, hAl⟩ := closeLamPub_eq_lamsOf params body fvParams
  rw [← closeLam_eq h₂] at hP
  rw [← closeLam_eq hres] at hA
  rw [hM] at hP
  obtain ⟨dsM', hl', hP2⟩ := absAllAt_lamsOf (P.map localDepth) 0 dsM
    (absAllAt 0 (rest.map localDepth) B)
  rw [hP2] at hP
  obtain ⟨-, hX⟩ := lamsOf_inj (ds := dsA) (ds' := dsP) (hA.symm.trans hP) (by omega)
  obtain ⟨dsl₀, Y₀, hbody, hl₀, hy₀⟩ := inv_absAllAt (params.map localDepth) hX
  have hshape' : BodyShape r rest.length (absAllAt (0 + dsM.length) (P.map localDepth)
      (absAllAt 0 (rest.map localDepth) B)) := by
    rw [hMl]; exact shape.abstractAll _ _
  rw [← hy₀] at hshape'
  have hN : dsl₀.length = rest.length := by omega
  have hY : BodyShape r rest.length Y₀ := BodyShape.of_abstractAll _ (by omega) hshape'
  obtain ⟨m, F, C, hm', hF, hC, rfl⟩ := hY
  exact ⟨dsl₀, m, F, C, hbody, hN, hm', hF, hC⟩

/-- **A fold call of the shadow block is a restorable call.** Its callee is the recursor head of
a shadow member, hence an alias key outside the auxiliary slots. -/
theorem callShape_of_fold_call {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {pc : PubCall} {pre : List Expr}
    (h : ∃ (t : Nat) (target : Member), shadow.members[t]? = some target ∧
      pc.head = recursorHead shadow target ∧
      CloseLam Abs (.app (apps (apps pc.head pre) pc.indices) (apps pc.field pc.args))
        pc.args pc.call) :
    CallShape (restoration c p shadow aux) pc.call := by
  obtain ⟨t, target, ht, hhead, hclose⟩ := h
  rw [hhead] at hclose
  obtain ⟨j, hj⟩ := shadow_rec_alias cert ht
  exact callShape_of_closeLam (by simpa [recursorHead] using hclose)
    (shadow_rec_not_auxSlot cert (List.mem_of_getElem? ht)) (List.mem_map.mpr ⟨_, hj, rfl⟩)

/-- **The restored rule, structurally.** With the fold's rule closed over `P ++ rest`, and the
restoration's `body` over its own `params`, the restored body is a `λ`-telescope of restored
domains over the same minor and fields with each recursive call restored in form. -/
theorem restoredRule_restores {r : Restoration} {B k body body' minor : Expr}
    {fields calls P rest params : List Expr} {rparams : List Expr}
    (hB : B = apps (apps minor fields) calls)
    (hfold : CloseLam Abs B (P ++ rest) k) (hres : CloseLam Abs body params k)
    (nd : (rest.map localDepth).Nodup) (hm : minor ∈ rest) (hfs : ∀ f ∈ fields, f ∈ rest)
    (hc : ∀ c ∈ calls, CallShape r c) (hlen : params.length = P.length)
    (hrestore : Restore r rparams body body') :
    ∃ (ds ds' : List Expr) (m : Nat) (F C C' : List Expr),
      body = lamsOf ds (apps (apps (.bvar m) F) C) ∧
      body' = lamsOf ds' (apps (apps (.bvar m) F) C') ∧
      ds.length = rest.length ∧ m < rest.length ∧ (∀ f ∈ F, ∃ i, i < rest.length ∧ f = .bvar i) ∧
      RestoreAll r rparams ds ds' ∧ CallsRestored r rparams C C' := by
  obtain ⟨ds, m, F, C, hbody, hl, hm', hF, hC⟩ :=
    restoredRule_body_shape hB hfold hres nd hm hfs hc hlen
  subst hbody
  obtain ⟨ds', C', hb', hds, hCs⟩ := restore_rule_body
    (fun x hx => by obtain ⟨i, -, rfl⟩ := hF x hx; exact ⟨i, rfl⟩) hC hrestore
  exact ⟨ds, ds', m, F, C, C', rfl, hb', hl, hm', hF, hds, hCs⟩

end VLean.Families.NestedAbsInversion
