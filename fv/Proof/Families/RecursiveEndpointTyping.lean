import Proof.Families.RecursiveWalkValue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- The selected endpoint is a type after every fitting sequence of
actual function arguments. Only reached argument values are quantified. -/
def OpenedEndpointTyped {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    (Nat → V) → List Expr → List Expr → Expr → Prop
  | σ, .fvar d _ :: args, A :: domains, terminal =>
      ∀ value, value ∈ˢ eval M φ σ ConLeche.ρ₀ (term n id A) →
        OpenedEndpointTyped n M φ (setF σ d value) args domains terminal
  | σ, [], _, terminal | σ, _, [], terminal => IsTy (eval M φ σ ConLeche.ρ₀ (term n id terminal))
  | σ, _ :: args, _ :: domains, terminal => OpenedEndpointTyped n M φ σ args domains terminal

/-- The core typing checks carried by a field view supply the endpoint
type fact needed by function-field accessibility. -/
theorem OpensWith.terminalTyped {ann Γ mode t cursor terminal args domains}
    (opening : Opens ann Γ mode 0 t args domains cursor) (reduce : Reduces Γ cursor terminal)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (source : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = source i) :
    OpenedEndpointTyped n m.M φ source args domains terminal := by
  generalize hs : 0 = shared at opening
  induction opening generalizing w σ source with
  | nil =>
    have after := formed.reduce m ag reduce
    change IsTy (eval m.M φ source ConLeche.ρ₀ (term n id terminal))
    rw [← readAtWorld w n source σ same terminal after.scope ConLeche.ρ₀]
    exact after.type.2
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have red : Reduces Γ t (.pi A B) := head.imp_right And.right
    have pi := formed.reduce m ag red
    have annotation := pi.domain.stripped m ag (strip rfl) cv typed
    obtain ⟨domainEq,next⟩ := pi.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
    intro value fit
    have carried : value ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) := by
      rw [← domainEq,readAtWorld w n source σ same A pi.scope.1 ConLeche.ρ₀]
      exact fit
    let source' := setF source d value
    let compact' := setF σ w.depth value
    have same' : ∀ i, (w.bind d).available i → compact' ((w.bind d).index i) = source' i := by
      intro i hi
      rcases hi with ⟨old,lt⟩ | rfl
      · simp [compact',source',World.bind,extend,Nat.ne_of_lt lt,setF,
          Nat.ne_of_lt (w.below i old),same i old]
      · simp [compact',source',World.bind,extend,setF]
    exact ih reduce (next value carried) source' same' rfl

end VLean.Core.Families
