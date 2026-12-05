import Proof.Families.RecursiveModelTransfer
import ConLeche.Model.Inductives.CtorCrest

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-! Generic value transport for restoring a private stage's terms into a
public model. A whole application of a private head to the exact parameter
variables `b, …, b+p-1` is replaced by an image (`ConLeche.Expr.replaceApps`). With
`p = 0` the same replacement renames constants. The only semantic premise is
`images`: each image, read in the public model, is the private head's value
at those parameters. Nothing here asserts that a nested declaration supplies
such images. -/

variable {V : Type _} [ConLeche.SetTheory V]

/-- The restored term, read in the public model, has the private term's
value in the private model. -/
theorem restoredEval {M Ms : ConLeche.Name → List Nat → V} (shadow : List ConLeche.Name)
    (away : ∀ c, shadow.contains c = false → Ms c = M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, Ms c = M c)
    (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr) (b p : Nat) (φ : ConLeche.Name → Nat) (σ : Nat → V)
    (imagesClear : ∀ c us h, sub c us = some h → h.nestOcc shadow 0 0 = false)
    (images : ∀ c us h, sub c us = some h → ∀ ρ : Nat → V,
      eval M φ σ ρ h = appList (Ms c (us.map (ConLeche.Level.eval φ))) ((List.range p).map fun i => σ (b + i)))
    (e : ConLeche.Expr) (clear : (e.replaceApps sub b p).nestOcc shadow 0 0 = false) (ρ : Nat → V) :
    eval M φ σ ρ (e.replaceApps sub b p) = eval Ms φ σ ρ e := by
  have hf : ∀ c us h, sub c us = some h → ∀ ρ : Nat → V,
      eval Ms φ σ ρ h = appList (Ms c (us.map (ConLeche.Level.eval φ))) ((List.range p).map fun i => σ (b + i)) := by
    intro c us h hit ρ
    rw [evalClearTotal shadow away literals φ σ h (imagesClear c us h hit) ρ]
    exact images c us h hit ρ
  rw [← evalClearTotal shadow away literals φ σ _ clear ρ]
  exact eval_replaceApps hf e ρ

/-- Membership in a private term's value is membership in the restored
public term's value. -/
theorem restoredMem {M Ms : ConLeche.Name → List Nat → V} (shadow : List ConLeche.Name)
    (away : ∀ c, shadow.contains c = false → Ms c = M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, Ms c = M c)
    (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr) (b p : Nat) (φ : ConLeche.Name → Nat) (σ : Nat → V)
    (imagesClear : ∀ c us h, sub c us = some h → h.nestOcc shadow 0 0 = false)
    (images : ∀ c us h, sub c us = some h → ∀ ρ : Nat → V,
      eval M φ σ ρ h = appList (Ms c (us.map (ConLeche.Level.eval φ))) ((List.range p).map fun i => σ (b + i)))
    (e : ConLeche.Expr) (clear : (e.replaceApps sub b p).nestOcc shadow 0 0 = false) (ρ : Nat → V)
    {x : V} (mem : x ∈ˢ eval Ms φ σ ρ e) :
    x ∈ˢ eval M φ σ ρ (e.replaceApps sub b p) := by
  rw [restoredEval shadow away literals sub b p φ σ imagesClear images e clear ρ]
  exact mem

/-- An equation between private terms holds between their restorations in
the public model. -/
theorem restoredEquation {M Ms : ConLeche.Name → List Nat → V} (shadow : List ConLeche.Name)
    (away : ∀ c, shadow.contains c = false → Ms c = M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, Ms c = M c)
    (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr) (b p : Nat) (φ : ConLeche.Name → Nat) (σ : Nat → V)
    (imagesClear : ∀ c us h, sub c us = some h → h.nestOcc shadow 0 0 = false)
    (images : ∀ c us h, sub c us = some h → ∀ ρ : Nat → V,
      eval M φ σ ρ h = appList (Ms c (us.map (ConLeche.Level.eval φ))) ((List.range p).map fun i => σ (b + i)))
    (l r : ConLeche.Expr) (clearL : (l.replaceApps sub b p).nestOcc shadow 0 0 = false)
    (clearR : (r.replaceApps sub b p).nestOcc shadow 0 0 = false) (ρ : Nat → V)
    (same : eval Ms φ σ ρ l = eval Ms φ σ ρ r) :
    eval M φ σ ρ (l.replaceApps sub b p) = eval M φ σ ρ (r.replaceApps sub b p) := by
  rw [restoredEval shadow away literals sub b p φ σ imagesClear images l clearL ρ,
    restoredEval shadow away literals sub b p φ σ imagesClear images r clearR ρ]
  exact same

/-- Renaming private constants (`p = 0`): every renamed head reads, in the
public model, as its private counterpart. -/
theorem renamedEval {M Ms : ConLeche.Name → List Nat → V} (shadow : List ConLeche.Name)
    (away : ∀ c, shadow.contains c = false → Ms c = M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, Ms c = M c)
    (rename : ConLeche.Name → Option ConLeche.Name)
    (renamedClear : ∀ c c', rename c = some c' → shadow.contains c' = false)
    (agree : ∀ c c', rename c = some c' → M c' = Ms c)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (e : ConLeche.Expr)
    (clear : (e.replaceApps (fun c us => (rename c).map (fun c' => .const c' us)) 0 0).nestOcc shadow 0 0 = false)
    (ρ : Nat → V) :
    eval M φ σ ρ (e.replaceApps (fun c us => (rename c).map (fun c' => .const c' us)) 0 0) = eval Ms φ σ ρ e := by
  apply restoredEval shadow away literals _ 0 0 φ σ _ _ e clear ρ
  · intro c us h hit
    obtain ⟨c',named,rfl⟩ := Option.map_eq_some_iff.mp hit
    simpa [ConLeche.Expr.nestOcc] using renamedClear c c' named
  · intro c us h hit ρ
    obtain ⟨c',named,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp [eval_const,agree c c' named,appList]

end VLean.Core.Families
