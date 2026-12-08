import Spec.Rules.Families.NestedPublicStreamComparison
import Proof.Families.NestedPublicInferCertificate
import Proof.Families.NestedPublicCompareCertificate

/-!
# The finite producer of the public stream comparison

`lambdaTeleAtB` decides `LambdaTeleAt`: the leading `λ`s of two right-hand sides are peeled while both
bodies are `λ`s, each level's domains compared by `compareAtB` (the right domain opened over the
variables so far, the variable taking it, the left domain opened in the same bulk pass), and at the
innermost level the two opened bodies are syntactically equal and typed by `inferAtTypeG` at the next
depth. `streamCompareAtB` is `compareAtB` on whole terms or `lambdaTeleAtB` at the circuit's limit.

`streamCompareAtB_sound` gives `StreamCompareAt source stage ps view depth a b` assuming `HeadSupport`
and that the literal slots come from literal-basis entries (the data-only form of the inference
producer's premise). Nothing runs a checker.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicStreamCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedPublicCompareCertificate

/-- **The `λ` telescope, decided.** `fuel` bounds the number of peeled levels. -/
def lambdaTeleAtB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel : Nat) :
    Nat → Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr → ConLeche.Expr →
      ConLeche.Expr → Bool
  | 0, depth, fvs, t₁, b₁, t₂, b₂ =>
    match b₁, b₂ with
    | .lam _ _, .lam _ _ => false
    | _, _ =>
      compareAtB stage view ps depth (t₁.instantiateList fvs) (t₂.instantiateList fvs) &&
        (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs) ==
          b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) &&
        (inferAtTypeG natSlot strSlot stage view ps nfuel tfuel (depth + 1)
          (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))).isSome
  | f + 1, depth, fvs, t₁, b₁, t₂, b₂ =>
    match b₁, b₂ with
    | .lam a c, .lam a' c' =>
      compareAtB stage view ps depth (t₁.instantiateList fvs) (t₂.instantiateList fvs) &&
        lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel f (depth + 1)
          (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c'
    | _, _ =>
      compareAtB stage view ps depth (t₁.instantiateList fvs) (t₂.instantiateList fvs) &&
        (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs) ==
          b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) &&
        (inferAtTypeG natSlot strSlot stage view ps nfuel tfuel (depth + 1)
          (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))).isSome

/-- **The stream comparison of two right-hand sides, decided.** -/
def streamCompareAtB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel depth : Nat) (a b : ConLeche.Expr) : Bool :=
  compareAtB stage view ps depth a b ||
    match a, b with
    | .lam t x, .lam t' x' =>
      lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel comparisonLimit depth [] t x t' x'
    | _, _ => false

theorem lambdaTeleAtB_zero_pair (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel depth : Nat) (fvs : List ConLeche.Expr)
    (t₁ a c t₂ a' c' : ConLeche.Expr) :
    lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel 0 depth fvs t₁ (.lam a c) t₂ (.lam a' c') =
      false := by
  rw [lambdaTeleAtB]

theorem lambdaTeleAtB_succ_pair (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel f depth : Nat) (fvs : List ConLeche.Expr)
    (t₁ a c t₂ a' c' : ConLeche.Expr) :
    lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel (f + 1) depth fvs t₁ (.lam a c) t₂ (.lam a' c') =
      (compareAtB stage view ps depth (t₁.instantiateList fvs) (t₂.instantiateList fvs) &&
        lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel f (depth + 1)
          (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c') := by
  rw [lambdaTeleAtB]

theorem lambdaTeleAtB_other (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel tfuel f depth : Nat) (fvs : List ConLeche.Expr)
    (t₁ b₁ t₂ b₂ : ConLeche.Expr)
    (hp : ¬∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c') :
    lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel f depth fvs t₁ b₁ t₂ b₂ =
      (compareAtB stage view ps depth (t₁.instantiateList fvs) (t₂.instantiateList fvs) &&
        (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs) ==
          b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs)) &&
        (inferAtTypeG natSlot strSlot stage view ps nfuel tfuel (depth + 1)
          (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))).isSome) := by
  cases f <;> cases b₁ <;> cases b₂ <;> first
    | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim
    | (simp only [lambdaTeleAtB])

theorem lambdaTeleAtB_sound {source : Environment} (natSlot strSlot : Option Nat)
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s) {stage : Context}
    {view : ConLeche.Env} (hv : HeadSupport stage view) {ps : List ConLeche.Name} (nfuel tfuel : Nat) :
    ∀ (f depth : Nat) (fvs : List ConLeche.Expr) (t₁ b₁ t₂ b₂ : ConLeche.Expr),
      lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel f depth fvs t₁ b₁ t₂ b₂ = true →
      ∃ n, n ≤ f ∧ LambdaTeleAt source stage ps view n depth fvs t₁ b₁ t₂ b₂ := by
  have stop : ∀ (f depth : Nat) (fvs : List ConLeche.Expr) (t₁ b₁ t₂ b₂ : ConLeche.Expr),
      (¬∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c') →
      lambdaTeleAtB natSlot strSlot stage view ps nfuel tfuel f depth fvs t₁ b₁ t₂ b₂ = true →
      LambdaTeleAt source stage ps view 0 depth fvs t₁ b₁ t₂ b₂ := by
    intro f depth fvs t₁ b₁ t₂ b₂ nb h
    rw [lambdaTeleAtB_other natSlot strSlot stage view ps nfuel tfuel f depth fvs t₁ b₁ t₂ b₂ nb] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, he⟩, ht⟩ := h
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp ht
    refine .stop (compareAtB_sound hv hd) ?_ he ⟨ty, inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel _ _ _ _ hty⟩
    cases b₁ <;> cases b₂ <;> first | rfl | exact (nb ⟨_, _, _, _, rfl, rfl⟩).elim
  intro f
  induction f with
  | zero =>
    intro depth fvs t₁ b₁ t₂ b₂ h
    by_cases hp : ∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c'
    · obtain ⟨a, c, a', c', rfl, rfl⟩ := hp
      rw [lambdaTeleAtB_zero_pair] at h; exact absurd h (by simp)
    · exact ⟨0, Nat.le_refl _, stop 0 depth fvs t₁ b₁ t₂ b₂ hp h⟩
  | succ f ih =>
    intro depth fvs t₁ b₁ t₂ b₂ h
    by_cases hp : ∃ a c a' c' : ConLeche.Expr, b₁ = .lam a c ∧ b₂ = .lam a' c'
    · obtain ⟨a, c, a', c', rfl, rfl⟩ := hp
      rw [lambdaTeleAtB_succ_pair] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hd, h⟩ := h
      obtain ⟨n, hn, rest⟩ := ih _ _ _ _ _ _ h
      exact ⟨n + 1, by omega, .peel (compareAtB_sound hv hd) rest⟩
    · exact ⟨0, Nat.zero_le _, stop (f + 1) depth fvs t₁ b₁ t₂ b₂ hp h⟩

theorem streamCompareAtB_sound {source : Environment} (natSlot strSlot : Option Nat)
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s) {stage : Context}
    {view : ConLeche.Env} (hv : HeadSupport stage view) {ps : List ConLeche.Name} (nfuel tfuel depth : Nat)
    {a b : ConLeche.Expr} (h : streamCompareAtB natSlot strSlot stage view ps nfuel tfuel depth a b = true) :
    StreamCompareAt source stage ps view depth a b := by
  unfold streamCompareAtB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (compareAtB_sound hv h)
  · cases a <;> cases b <;> simp at h
    rename_i t x t' x'
    obtain ⟨n, hn, tele⟩ := lambdaTeleAtB_sound natSlot strSlot hNatE hStrE hv nfuel tfuel _ _ _ _ _ _ _ h
    exact Or.inr ⟨n, t, x, t', x', hn, rfl, rfl, tele⟩

end VLean.FamilySoundness.NestedPublicStreamCertificate
