import Spec.Rules.Families.NestedPublicComparison
import Proof.Families.NestedPublicNormalCertificate
import Proof.Families.NestedValueAliasComparison

/-!
# The finite numeric comparison producer of the public rule

`scalarB` decides the scalar leaves of `ScalarCompare`: equal syntax up to positively equivalent sort
levels (`levelShapeB`), a stored identity wrapper against its rigid type (`wrapperB` and
`encodedRigidB`), a stored monomorphic value alias against its rigid value (`valueAliasDefB` and
`encodedRigidB`), and two terms that head-reduce to one rigid type, one of them a positive non-proof
head. `compareB` and `telescopeB` are `convB` and `binderB` with `scalarB` for the leaf: the `∀`
telescopes are opened in the checker's order, the right domain's fresh variable on both sides.
Every domain is a `CompareDerivation`, even a syntactically equal one (a level-reflexive scalar).

`compareB_sound` and `telescopeB_sound` give the Spec derivations; `compareAtB_sound` gives `CompareAt`
at the circuit's limit. They assume `HeadSupport stage view` (the stage's inductive slots that the view stores have type
facts; a source view gives it). No checker operation is run.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicCompareCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedDefinitionChain
  VLean.FamilySoundness.NestedSourceView VLean.FamilySoundness.NestedPublicNormalCertificate
  VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedValueAliasComparison
  VLean.FamilySoundness.NestedWrapperCompare

/-! ## The scalar leaves -/

/-- Equal syntax up to positively equivalent sort levels, decided. -/
def levelShapeB : ConLeche.Expr → ConLeche.Expr → Bool
  | a, b =>
    a == b ||
      match a, b with
      | .sort u, .sort v => ConLeche.Level.isEquiv u v == some true
      | .forallE a b, .forallE a' b' => levelShapeB a a' && levelShapeB b b'
      | _, _ => false

theorem levelShapeB_sound : ∀ {a b : ConLeche.Expr}, levelShapeB a b = true → LevelShape a b
  | a, b, h => by
    unfold levelShapeB at h
    by_cases hb : (a == b) = true
    · rw [eq_of_beq hb]; exact .refl _
    · have hb' : (a == b) = false := by simpa using hb
      rw [hb'] at h
      cases a <;> cases b <;> simp at h
      · exact .sort _ _ h
      · exact .pi (levelShapeB_sound h.1) (levelShapeB_sound h.2)

/-- Fuel of the head reductions inside a scalar leaf. -/
def scalarFuel : Nat := 256

/-- A rigid type or a stored alias with rigid value. -/
def wrapperTypeB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (T : ConLeche.Expr) : Bool :=
  encodedRigidB stage view ps T ||
    match T with
    | .const C [] =>
      match view.find? C with
      | some (.defnInfo cv value _) =>
        cv.levelParams.isEmpty && (match cv.type with | .sort _ => true | _ => false) &&
          encodedRigidB stage view ps value
      | _ => false
    | _ => false

/-- The type `T` against a stored wrapper application of it. -/
def wrapperSideB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (T W : ConLeche.Expr) : Bool :=
  match W with
  | .app (.app (.const c [_]) T') _ =>
    T' == T && wrapperB view c && wrapperTypeB stage view ps T
  | _ => false

/-- A nullary constant against its stored value, a rigid type. -/
def aliasSideB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (a b : ConLeche.Expr) : Bool :=
  match a with
  | .const c [] => valueAliasDefB view c b && encodedRigidB stage view ps b
  | _ => false

/-- Two terms that head-reduce to one rigid type, one a non-proof head. -/
def headSideB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (a b : ConLeche.Expr) : Bool :=
  match headReduce scalarFuel a, headReduce scalarFuel b with
  | some na, some nb =>
    na == nb && encodedRigidB stage view ps na && (nonProofHead view a || nonProofHead view b)
  | _, _ => false

/-- **A scalar leaf, decided.** -/
def scalarB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (a b : ConLeche.Expr) : Bool :=
  levelShapeB a b || wrapperSideB stage view ps a b || wrapperSideB stage view ps b a ||
    aliasSideB stage view ps a b || aliasSideB stage view ps b a || headSideB stage view ps a b

theorem wrapperSideB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {T W : ConLeche.Expr}
    (h : wrapperSideB stage view ps T W = true) :
    ScalarCompare stage ps view T W ∧ ScalarCompare stage ps view W T := by
  unfold wrapperSideB at h
  split at h
  · rename_i c l T' v
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hw⟩, hr⟩ := h
    obtain ⟨u, S, wd⟩ := wrapperB_sound hw
    unfold wrapperTypeB at hr
    simp only [Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact ⟨.wrapper c u S l T' v wd.stored (encodedRigidB_sound hv hr),
        .wrapperRev c u S l T' v wd.stored (encodedRigidB_sound hv hr)⟩
    · split at hr
      · rename_i C
        split at hr
        · rename_i cv value hint heq
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hr
          obtain ⟨⟨hp, ht⟩, rigid⟩ := hr
          split at ht
          · rename_i level htype
            have alias : ValueAliasAt view C value := ⟨cv, hint, level, heq, hp, htype⟩
            exact ⟨.wrapperAlias c u S l C value v wd.stored alias (encodedRigidB_sound hv rigid),
              .wrapperAliasRev c u S l C value v wd.stored alias (encodedRigidB_sound hv rigid)⟩
          · contradiction
        · contradiction
      · contradiction
  · contradiction

theorem aliasSideB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {a b : ConLeche.Expr}
    (h : aliasSideB stage view ps a b = true) :
    ScalarCompare stage ps view a b ∧ ScalarCompare stage ps view b a := by
  unfold aliasSideB at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at h
    have st := (valueAliasDefB_sound h.1).stored
    have rg := encodedRigidB_sound hv h.2
    exact ⟨.alias c b st rg, .aliasRev c b st rg⟩
  · contradiction

theorem headSideB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {a b : ConLeche.Expr}
    (h : headSideB stage view ps a b = true) : ScalarCompare stage ps view a b := by
  unfold headSideB at h
  cases ha : headReduce scalarFuel a with
  | none => simp [ha] at h
  | some na =>
    cases hb : headReduce scalarFuel b with
    | none => simp [ha, hb] at h
    | some nb =>
      simp only [ha, hb, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hr⟩, hn⟩ := h
      exact .head (encodedRigidB_sound hv hr) (headSteps_toReduction (headReduce_sound _ _ _ ha))
        (headSteps_toReduction (headReduce_sound _ _ _ hb)) hn

theorem scalarB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {a b : ConLeche.Expr}
    (h : scalarB stage view ps a b = true) : ScalarCompare stage ps view a b := by
  unfold scalarB at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact .levels (levelShapeB_sound h)
  · exact (wrapperSideB_sound hv h).1
  · exact (wrapperSideB_sound hv h).2
  · exact (aliasSideB_sound hv h).1
  · exact (aliasSideB_sound hv h).2
  · exact headSideB_sound hv h

/-! ## The `∀` telescopes -/

mutual
/-- **A comparison, decided**: a scalar leaf, or two `∀`s whose telescope `telescopeB` accepts. -/
def compareB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (fuel d : Nat)
    (a b : ConLeche.Expr) : Bool :=
  scalarB stage view ps a b ||
    match h : fuel, a, b with
    | f + 1, .forallE t x, .forallE t' x' => telescopeB stage view ps f d [] t x t' x'
    | _, _, _ => false
termination_by 2 * fuel
decreasing_by omega

/-- **The telescope, decided**, in the checker's order: each level's domains are compared opened over
the variables so far, the variable taking the right domain. -/
def telescopeB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name)
    (fuel depth : Nat) (fvs : List ConLeche.Expr) (a b a' b' : ConLeche.Expr) : Bool :=
  match h : fuel, b, b' with
  | f + 1, .forallE t x, .forallE t' x' =>
    compareB stage view ps (f + 1) depth (a.instantiateList fvs) (a'.instantiateList fvs) &&
      telescopeB stage view ps f (depth + 1) (.fvar depth (a'.instantiateList fvs) :: fvs) t x t' x'
  | 0, .forallE _ _, .forallE _ _ => false
  | _, _, _ =>
    compareB stage view ps fuel depth (a.instantiateList fvs) (a'.instantiateList fvs) &&
      compareB stage view ps fuel (depth + 1)
        (b.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))
        (b'.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))
termination_by 2 * fuel + 1
decreasing_by all_goals omega
end

theorem compareB_pi (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (f d : Nat)
    (t x t' x' : ConLeche.Expr) :
    compareB stage view ps (f + 1) d (.forallE t x) (.forallE t' x') =
      (scalarB stage view ps (.forallE t x) (.forallE t' x') ||
        telescopeB stage view ps f d [] t x t' x') := by
  rw [compareB]

theorem compareB_flat (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (fuel d : Nat)
    (a b : ConLeche.Expr)
    (hp : ¬(∃ f t x t' x', fuel = f + 1 ∧ a = ConLeche.Expr.forallE t x ∧ b = ConLeche.Expr.forallE t' x')) :
    compareB stage view ps fuel d a b = scalarB stage view ps a b := by
  rw [compareB]
  all_goals (cases fuel <;> cases a <;> cases b <;> first
    | exact (hp ⟨_, _, _, _, _, rfl, rfl, rfl⟩).elim
    | (simp; done)
    | (intros; simp_all))

theorem telescopeB_next (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (f depth : Nat)
    (fvs : List ConLeche.Expr) (a t x a' t' x' : ConLeche.Expr) :
    telescopeB stage view ps (f + 1) depth fvs a (.forallE t x) a' (.forallE t' x') =
      (compareB stage view ps (f + 1) depth (a.instantiateList fvs) (a'.instantiateList fvs) &&
        telescopeB stage view ps f (depth + 1) (.fvar depth (a'.instantiateList fvs) :: fvs) t x t' x') := by
  rw [telescopeB]

theorem telescopeB_zero (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (depth : Nat)
    (fvs : List ConLeche.Expr) (a t x a' t' x' : ConLeche.Expr) :
    telescopeB stage view ps 0 depth fvs a (.forallE t x) a' (.forallE t' x') = false := by
  rw [telescopeB]

theorem telescopeB_last (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (fuel depth : Nat)
    (fvs : List ConLeche.Expr) (a b a' b' : ConLeche.Expr)
    (hp : ¬∃ t x t' x', b = ConLeche.Expr.forallE t x ∧ b' = ConLeche.Expr.forallE t' x') :
    telescopeB stage view ps fuel depth fvs a b a' b' =
      (compareB stage view ps fuel depth (a.instantiateList fvs) (a'.instantiateList fvs) &&
        compareB stage view ps fuel (depth + 1)
          (b.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))
          (b'.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))) := by
  rw [telescopeB]
  all_goals (cases fuel <;> cases b <;> cases b' <;> first
    | rfl | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim
    | (intros; simp_all))

theorem compare_telescope_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} :
    ∀ f : Nat,
      (∀ d a b, compareB stage view ps f d a b = true → CompareDerivation stage ps view f d a b) ∧
      (∀ depth fvs a b a' b', telescopeB stage view ps f depth fvs a b a' b' = true →
        TelescopeComparison stage ps view f depth fvs a b a' b') := by
  intro f
  induction f with
  | zero =>
    have hc : ∀ d a b, compareB stage view ps 0 d a b = true → CompareDerivation stage ps view 0 d a b := by
      intro d a b h
      rw [compareB_flat stage view ps 0 d a b (by rintro ⟨g, _⟩; omega)] at h
      exact .scalar 0 d (scalarB_sound hv h)
    refine ⟨hc, ?_⟩
    intro depth fvs a b a' b' h
    by_cases hp : ∃ t x t' x', b = ConLeche.Expr.forallE t x ∧ b' = ConLeche.Expr.forallE t' x'
    · obtain ⟨t, x, t', x', rfl, rfl⟩ := hp
      rw [telescopeB_zero] at h; exact absurd h (by simp)
    · rw [telescopeB_last stage view ps 0 depth fvs a b a' b' hp] at h
      simp only [Bool.and_eq_true] at h
      exact .last (hc _ _ _ h.1) (by
        cases b <;> cases b' <;> first | rfl | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim) (hc _ _ _ h.2)
  | succ g ih =>
    have hc : ∀ d a b, compareB stage view ps (g + 1) d a b = true →
        CompareDerivation stage ps view (g + 1) d a b := by
      intro d a b h
      by_cases hp : ∃ t x t' x', a = ConLeche.Expr.forallE t x ∧ b = ConLeche.Expr.forallE t' x'
      · obtain ⟨t, x, t', x', rfl, rfl⟩ := hp
        rw [compareB_pi] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .scalar _ _ (scalarB_sound hv h)
        · exact .pi (ih.2 d [] t x t' x' h)
      · rw [compareB_flat stage view ps (g + 1) d a b (by
          rintro ⟨g', t, x, t', x', _, rfl, rfl⟩; exact hp ⟨_, _, _, _, rfl, rfl⟩)] at h
        exact .scalar _ _ (scalarB_sound hv h)
    refine ⟨hc, ?_⟩
    intro depth fvs a b a' b' h
    by_cases hp : ∃ t x t' x', b = ConLeche.Expr.forallE t x ∧ b' = ConLeche.Expr.forallE t' x'
    · obtain ⟨t, x, t', x', rfl, rfl⟩ := hp
      rw [telescopeB_next] at h
      simp only [Bool.and_eq_true] at h
      exact .next (hc _ _ _ h.1) (ih.2 _ _ _ _ _ _ h.2)
    · rw [telescopeB_last stage view ps (g + 1) depth fvs a b a' b' hp] at h
      simp only [Bool.and_eq_true] at h
      exact .last (hc _ _ _ h.1) (by
        cases b <;> cases b' <;> first | rfl | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim) (hc _ _ _ h.2)

theorem compareB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {fuel d : Nat}
    {a b : ConLeche.Expr} (h : compareB stage view ps fuel d a b = true) :
    CompareDerivation stage ps view fuel d a b :=
  (compare_telescope_sound hv fuel).1 d a b h

theorem telescopeB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {fuel depth : Nat}
    {fvs : List ConLeche.Expr} {a b a' b' : ConLeche.Expr}
    (h : telescopeB stage view ps fuel depth fvs a b a' b' = true) :
    TelescopeComparison stage ps view fuel depth fvs a b a' b' :=
  (compare_telescope_sound hv fuel).2 depth fvs a b a' b' h

/-- **The comparison at the circuit's limit, decided.** -/
def compareAtB (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (depth : Nat)
    (a b : ConLeche.Expr) : Bool :=
  compareB stage view ps comparisonLimit depth a b

theorem compareAtB_sound {stage : Context} {view : ConLeche.Env}
    (hv : HeadSupport stage view) {ps : List ConLeche.Name} {depth : Nat}
    {a b : ConLeche.Expr} (h : compareAtB stage view ps depth a b = true) :
    CompareAt stage ps view depth a b :=
  ⟨comparisonLimit, Nat.le_refl _, compareB_sound hv h⟩

end VLean.FamilySoundness.NestedPublicCompareCertificate
