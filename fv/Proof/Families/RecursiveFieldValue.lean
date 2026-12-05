import Spec.Rules.Families.Recursive
import Proof.Families.TelescopeModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

/-- Read a recursive field after opening its argument telescope and
reducing the endpoint. Its endpoint remains a type at every fitting
argument list, including when that list is empty. -/
theorem RecursiveFieldView.read {ann Γ b member params depth domain terminal args domains cursor}
    (view : RecursiveFieldView ann Γ b member params depth domain terminal args domains cursor)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (w : World) (σ : Nat → V) (sc : Scoped w.available domain)
    (fr : Frame w.depth (term n w.index domain))
    (ok : FvarsOk model.M φ σ (term n w.index domain))
    (wt : WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index domain)) :
    let T := openTele model.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w args)
    TeleTy T ∧
      eval model.M φ σ ConLeche.ρ₀ (term n w.index domain) =
        piTele T (fun vs => eval model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
          (term n (openedWorld w args).index terminal)) ∧
      ∀ vs, FitsS T vs →
        WellDenotedTy model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
          (term n (openedWorld w args).index terminal) := by
  have opening := view.opens
  have reduce := view.reduces
  apply opening.readTelescope model ag φ w σ sc fr ok wt
    (fun w σ => eval model.M φ σ ConLeche.ρ₀ (term n w.index terminal))
    (fun w σ => WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index terminal))
  intro w σ sc fr ok wt
  let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
  obtain ⟨_,_,typed,equal⟩ := reduce.readType (r := r) model ag sc fr ok wt
  exact ⟨equal,typed⟩

/-- The selected field view also reads over the actual Pi domains,
which are the domains used in its walked separation telescope. -/
theorem RecursiveFieldView.readActual {ann Γ b member params depth domain terminal args domains cursor}
    (view : RecursiveFieldView ann Γ b member params depth domain terminal args domains cursor)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (w : World) (σ : Nat → V) (sc : Scoped w.available domain)
    (fr : Frame w.depth (term n w.index domain))
    (ok : FvarsOk model.M φ σ (term n w.index domain))
    (wt : WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index domain)) :
    let T := openTele model.M φ ConLeche.ρ₀ σ w.depth (actualDomains n w args domains)
    TeleTy T ∧
      eval model.M φ σ ConLeche.ρ₀ (term n w.index domain) =
        piTele T (fun vs => eval model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
          (term n (openedWorld w args).index terminal)) ∧
      ∀ vs, FitsS T vs →
        WellDenotedTy model.M φ (openedValues σ w.depth vs) ConLeche.ρ₀
          (term n (openedWorld w args).index terminal) := by
  have opening := view.opens
  have reduce := view.reduces
  apply opening.readActualTelescope model ag φ w σ sc fr ok wt
    (fun w σ => eval model.M φ σ ConLeche.ρ₀ (term n w.index terminal))
    (fun w σ => WellDenotedTy model.M φ σ ConLeche.ρ₀ (term n w.index terminal))
  intro w σ sc fr ok wt
  let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
  obtain ⟨_,_,typed,equal⟩ := reduce.readType (r := r) model ag sc fr ok wt
  exact ⟨equal,typed⟩

end VLean.Core.Families
