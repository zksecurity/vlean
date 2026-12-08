import Spec.Rules.Families.NestedPublicPositiveWalk

/-!
Inversions of the positive walk (`WalkAt`) at literal Pi and free-variable fields, used by the
class-agreement control: such a field has no head redex, so every normalization leaves it unchanged.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open ConLeche (NestKey NestHole NestFieldKind NestCtorNf PosJR)

/-- A term with no beta or zeta redex at its head. -/
def NoRedex (e : ConLeche.Expr) : Prop :=
  (∀ f a, e ≠ .app f a) ∧ ∀ t v b, e ≠ .letE t v b

theorem headReduction_fixed {e w : ConLeche.Expr} (h : HeadReduction e w) (nr : NoRedex e) : w = e := by
  induction h with
  | refl => rfl
  | beta ty body a => exact (nr.1 _ _ rfl).elim
  | zeta ty v body => exact (nr.2 _ _ _ rfl).elim
  | app _ a => exact (nr.1 _ _ rfl).elim
  | trans _ _ ih₁ ih₂ =>
    obtain rfl := ih₁ nr
    exact ih₂ nr

theorem mkAppN_constOrApp (args : List ConLeche.Expr) :
    ∀ f : ConLeche.Expr, ((∃ c us, f = .const c us) ∨ ∃ g a, f = .app g a) →
      (∃ c us, ConLeche.Expr.mkAppN f args = .const c us) ∨
        ∃ g a, ConLeche.Expr.mkAppN f args = .app g a := by
  induction args with
  | nil => intro f hf; exact hf
  | cons a as ih => intro f _; exact ih _ (.inr ⟨f, a, rfl⟩)

theorem mkAppN_const_not (c : ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    {e : ConLeche.Expr} (h : e = ConLeche.Expr.mkAppN (.const c us) args)
    (notConst : ∀ c us, e ≠ .const c us) (notApp : ∀ g a, e ≠ .app g a) : False := by
  rcases mkAppN_constOrApp args (.const c us) (.inl ⟨c, us, rfl⟩) with ⟨c', us', h'⟩ | ⟨g, a, h'⟩
  · exact notConst c' us' (h.trans h')
  · exact notApp g a (h.trans h')

theorem normal_fixed {stage : Context} {ps : List ConLeche.Name} {view : ConLeche.Env}
    {e w : ConLeche.Expr} (h : NormalAt stage ps view e w) (nr : NoRedex e)
    (notConst : ∀ c us, e ≠ .const c us) : w = e := by
  rcases h with h | ⟨n, _, h⟩
  · exact headReduction_fixed h.1 nr
  · cases h with
    | stop steps _ => exact headReduction_fixed steps nr
    | delta steps c us args _ _ _ head =>
      obtain rfl := headReduction_fixed steps nr
      exact (mkAppN_const_not c us args head notConst nr.1).elim

theorem noRedex_forallE (a b : ConLeche.Expr) : NoRedex (.forallE a b) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem noRedex_fvar (i : Nat) (t : ConLeche.Expr) : NoRedex (.fvar i t) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

variable {source : Environment} {stage : Context} {ps : List ConLeche.Name} {view : ConLeche.Env}
  {P : NestCtorNf → Prop} {ctx : ConLeche.NestCtx}

/-- A literal Pi field that mentions the block is walked by its body. -/
theorem field_pi {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
    {X B : ConLeche.Expr} {k : NestFieldKind} {nd : ConLeche.Expr}
    (h : WalkAt source stage ps view P ctx n (.field act prog dep kb (.forallE X B) k nd))
    (hocc : (ConLeche.Expr.forallE X B).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) :
    ∃ m k' nb, WalkAt source stage ps view P ctx m
        (.field act prog (dep + 1) (kb + 1) (B.instantiate1 (.fvar dep X)) k' nb) ∧
      nd = .forallE X (nb.abstract1 dep) := by
  cases h with
  | const hw hocc' =>
    rw [normal_fixed hw (noRedex_forallE X B) (fun _ _ h => by cases h)] at hocc'
    rw [hocc] at hocc'; cases hocc'
  | pi literal _ _ _ _ hb =>
    cases literal
    exact ⟨_, _, _, hb, rfl⟩
  | hole hw _ hfn =>
    rw [headReduction_fixed hw.1 (noRedex_forallE X B)] at hfn; cases hfn
  | frameHole hw _ hfn =>
    rw [headReduction_fixed hw.1 (noRedex_forallE X B)] at hfn; cases hfn
  | cont literal =>
    rcases literal with h | ⟨_, _, _, h, _⟩ <;> cases h

/-- A frame hole field is recorded as itself. -/
theorem field_frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
    {i : Nat} {T : ConLeche.Expr} {k : NestFieldKind} {nd : ConLeche.Expr}
    (h : WalkAt source stage ps view P ctx n (.field act prog dep kb (.fvar i T) k nd))
    (hi : ctx.hiAt 0 ≤ i)
    (hocc : (ConLeche.Expr.fvar i T).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) :
    nd = .fvar i T := by
  cases h with
  | const hw hocc' =>
    rw [normal_fixed hw (noRedex_fvar i T) (fun _ _ h => by cases h)] at hocc'
    rw [hocc] at hocc'; cases hocc'
  | pi literal => cases literal
  | hole hw _ hfn _ hhi =>
    rw [headReduction_fixed hw.1 (noRedex_fvar i T)] at hfn
    cases hfn; omega
  | frameHole hw => exact headReduction_fixed hw.1 (noRedex_fvar i T)
  | cont literal =>
    rcases literal with h | ⟨_, _, _, h, _⟩ <;> cases h

/-- A one-field telescope walks its field and ends at the instantiated body. -/
theorem tele_one {n : Nat} {act : List NestKey} {prog : List NestHole} {base : Nat}
    {a b : ConLeche.Expr} {ks : List NestFieldKind} {nds : List ConLeche.Expr} {res : ConLeche.Expr}
    (h : WalkAt source stage ps view P ctx n (.tele act prog base 1 0 (.forallE a b) ks nds res)) :
    ∃ m k nd, WalkAt source stage ps view P ctx m (.field act prog (base + 0) 0 a k nd) ∧
      nds = [nd] ∧ res = b.instantiate1 (.fvar (base + 0) a) := by
  cases h with
  | teleCons _ ha _ hb =>
    cases hb with
    | teleNil => exact ⟨_, _, _, ha, rfl, rfl⟩

/-- A single constructor's walk records its row. -/
theorem ctors_one {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} {names : List ConLeche.Name}
    {holes : List ConLeche.Expr} {cv : ConLeche.ConstantVal} {nF : Nat}
    (h : WalkAt source stage ps view P ctx n (.ctors act prog hi us ds names holes [(cv, nF)])) :
    ∃ crest m ks nds cur,
      ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) = some crest ∧
      WalkAt source stage ps view P ctx m (.tele act prog hi nF 0 crest ks nds cur) ∧
      P (ConLeche.nestCtorNf ctx prog hi us ds cv nds cur) := by
  cases h with
  | ctorsCons _ hcrest _ hrow _ htele => exact ⟨_, _, _, _, _, hcrest, htele, hrow⟩

end VLean.FamilySoundness.NestedRejection
