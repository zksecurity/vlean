import Proof.Families.RecursiveTargetSpine
import Proof.Families.RecursiveSpineReading
import Proof.Families.RecursivePrefixFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- A selected recursive field has one support bound. Its actual Pi
domains are hole-free, its endpoint is the canonical hole application,
and endpoint typing is used only along reached argument frames. -/
theorem RecursiveOpening.recursiveAccessible {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) {i : Nat}
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (hit : opening.walkedDomains[i]? = some (closeArguments args domains terminal))
    (base : Nat) (later : params.length+1+i ≤ base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) (Q : Nat → Nat → Prop) (R : FrameRel V)
    (agree : R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1))
    (levels : ∀ q arity, Q q arity → q < base)
    (admissible : Q params.length member.numIndices)
    (pointFree : w ≠ 0 → PtFreeOnF Q R)
    (typed : let e := opening.walkedTerm (closeArguments args domains terminal)
      ∀ σ τ, recursiveUnder base (recursiveSpineDomains M φ args.length base e) R σ τ →
        IsTy (evalF M φ (openRestE e base args.length) σ) ∧
        IsTy (evalF M φ (openRestE e base args.length) τ)) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    AccOnF w Q R (recursiveSpineBound M φ w base args.length e) (evalF M φ e) ∧
      SizeOnF w R (recursiveSpineBound M φ w base args.length e) := by
  intro e
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants injective hit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have withoutHoles : ∀ D ∈ ds, ∀ ρ,
      InvOnF (fun q => ¬ (params.length ≤ q ∧ q < params.length+1)) (fun σ => eval M φ σ ρ D) := by
    intro D mem ρ
    exact (invariant D mem ρ).mono (fun q allowed => allowed.1)
  have inputs := recursiveSpineInputs M φ (fun q => params.length ≤ q ∧ q < params.length+1)
    args.length base e last ds strip withoutHoles (fun q before => by omega) R agree
  obtain ⟨indices,count,endpoint,clear⟩ := opening.targetReading injective view target base (by omega) M φ
  have piInputs : RecursivePiInputs R (fun _ => True) base (recursiveSpineDomains M φ args.length base e)
      (holeAppF params.length indices) := by
    rw [← endpoint]
    exact recursivePiInputsOfEndpoint R (fun _ => True) base _ _ inputs typed
  obtain ⟨access,size,_,_⟩ := recursiveFunctionAccessible w base Q R (fun _ => True)
    (recursiveSpineDomains M φ args.length base e) params.length indices piInputs levels
    (count.symm ▸ admissible)
    (clear _ (recursiveUnderAgreesOff base _ R _ agree)) pointFree
  have spine : (e.stripPis args.length).isSome = true := by rw [strip]; rfl
  rw [recursiveSpineSupport M φ w args.length base e spine,
    recursiveSpineValue M φ args.length base e spine scope,endpoint]
  exact ⟨access,size⟩

end VLean.Core.Families
