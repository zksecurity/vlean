/- Exact InvImage used by the exported well-founded Nat definitions.
   Both universe parameters and the relation body are retained. -/
import Proof.TermAdmission.NatAddWitnessPrefix
import Proof.TermAdmission.EqualityElimination

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessInvImage
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev P : Expr := .sort .zero
def rel (T : Expr) := Expr.pi T (.pi T P)
def funTy (A B : Expr) := Expr.pi A B
private def A := Expr.fvar 0 (.sort u)
private def B := Expr.fvar 1 (.sort v)
private def r := Expr.fvar 2 (rel B)
private def f := Expr.fvar 3 (funTy A B)
private def x := Expr.fvar 4 A
private def y := Expr.fvar 5 A

def typeAt (α β : Level) : Expr :=
  .pi (.sort α) (.pi (.sort β) (.pi (.pi (.bvar 0) (.pi (.bvar 1) P))
    (.pi (.pi (.bvar 2) (.bvar 2)) (.pi (.bvar 3) (.pi (.bvar 4) P)))))
def valueAt (α β : Level) : Expr :=
  .lam (.sort α) (.lam (.sort β) (.lam (.pi (.bvar 0) (.pi (.bvar 1) P))
    (.lam (.pi (.bvar 2) (.bvar 2)) (.lam (.bvar 3) (.lam (.bvar 4)
      (.app (.app (.bvar 3) (.app (.bvar 2) (.bvar 1))) (.app (.bvar 2) (.bvar 0))))))))
def point : Point := ⟨234,.str .anonymous "InvImage",2,typeAt u v,.definition (valueAt u v)⟩

private theorem typeA (Γ : Context) : Core.Check Γ.1 Γ.2 A (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeB (Γ : Context) : Core.Check Γ.1 Γ.2 B (.sort v) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeSort (Γ : Context) (w : Level) : Core.Check Γ.1 Γ.2 (.sort w) (.sort (.succ w)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem relFormed (Γ : Context) : Core.Check Γ.1 Γ.2 (rel B) (.sort (.max v L)) := by
  have a := piAt (Γ := Γ) (d := 6) (typeB Γ) (typeSort Γ .zero) (k := .max v L)
    (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := Γ) (d := 5) (typeB Γ) a (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl)))
    (by decide) (by decide) rfl rfl
private theorem funFormed (Γ : Context) : Core.Check Γ.1 Γ.2 (funTy A B) (.sort (.imax u v)) :=
  piAt (Γ := Γ) (d := 5) (typeA Γ) (typeB Γ) (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem formed (Γ : Context) : ∃ w, HasSort Γ (typeAt u v) w := by
  let w₅ := Level.max u L
  let w₃ := Level.max (.imax u v) w₅
  let w₂ := Level.max (.max v L) w₃
  let w₁ := Level.max (.succ v) w₂
  let w₀ := Level.max (.succ u) w₁
  have f₅ := piAt (Γ := Γ) (d := 5) (typeA Γ) (typeSort Γ .zero) (k := w₅)
    (by dsimp [w₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₄ := piAt (Γ := Γ) (d := 4) (typeA Γ) f₅ (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl)))
    (by decide) (by decide) rfl rfl
  have f₃ := piAt (Γ := Γ) (d := 3) (funFormed Γ) f₄ (k := w₃)
    (by dsimp [w₃,w₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := Γ) (d := 2) (relFormed Γ) f₃ (k := w₂)
    (by dsimp [w₂,w₃,w₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := Γ) (d := 1) (typeSort Γ v) f₂ (k := w₁)
    (by dsimp [w₁,w₂,w₃,w₅]; familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨w₀,_,piAt (Γ := Γ) (d := 0) (typeSort Γ u) f₁
    (by dsimp [w₀,w₁,w₂,w₃,w₅]; familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private def body := Expr.app (.app r (.app f x)) (.app f y)
private theorem checkedBody (Γ : Context) : Core.Check Γ.1 Γ.2 body P := by
  have tf : Core.Check Γ.1 Γ.2 f (funTy A B) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have tx : Core.Check Γ.1 Γ.2 x A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ty : Core.Check Γ.1 Γ.2 y A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have tr : Core.Check Γ.1 Γ.2 r (rel B) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fx := appCheck (Γ := Γ) (A := A) (B := B) tf tx rfl (by decide) ⟨rfl,rfl⟩
  have fy := appCheck (Γ := Γ) (A := A) (B := B) tf ty rfl (by decide) ⟨rfl,rfl⟩
  have p := appCheck (Γ := Γ) (A := B) (B := .pi B P) tr fx rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := B) (B := P) p fy rfl (by decide) ⟨rfl,rfl⟩

private def b₅ := Example.bind 5 0 body
private def b₄ := Example.bind 4 0 (.lam A b₅)
private def b₃ := Example.bind 3 0 (.lam A b₄)
private def b₂ := Example.bind 2 0 (.lam (funTy A B) b₃)
private def b₁ := Example.bind 1 0 (.lam (rel B) b₂)
private def b₀ := Example.bind 0 0 (.lam (.sort v) b₁)

local macro "closeImage" : tactic => `(tactic| simp [agrees,Example.bind,A,B,funTy,rel])

theorem checked (Γ : Context) : Core.Check Γ.1 Γ.2 (valueAt u v) (typeAt u v) := by
  have h₅ := lamCheck (Γ := Γ) (d := 5) (D := A) (b := b₅) (typeA Γ)
    (by exact checkedBody Γ) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)
  have h₄ := lamCheck (Γ := Γ) (d := 4) (D := A) (b := b₄) (typeA Γ)
    (by exact h₅) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)
  have h₃ := lamCheck (Γ := Γ) (d := 3) (D := funTy A B) (b := b₃) (funFormed Γ)
    (by exact h₄) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)
  have h₂ := lamCheck (Γ := Γ) (d := 2) (D := rel B) (b := b₂) (relFormed Γ)
    (by exact h₃) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)
  have h₁ := lamCheck (Γ := Γ) (d := 1) (D := .sort v) (b := b₁) (typeSort Γ v)
    (by exact h₂) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)
  exact lamCheck (Γ := Γ) (d := 0) (D := .sort u) (b := b₀) (typeSort Γ u)
    (by exact h₁) (by decide) ⟨rfl,rfl⟩ (by closeImage) (by decide)

theorem step {Γ : Context} {auth : Point → Prop} (fresh : Fresh Γ 234) (matched : auth point) :
    PointStep auth Γ point (publishPoint Γ point) := by
  obtain ⟨k,formed⟩ := formed Γ
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : valueAt u v = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked Γ,.inl rfl⟩

theorem authenticated : Reserved.pointMatches (fun _ => none) point = true := by decide

end VLean.TermAdmission.NatWitnessInvImage
