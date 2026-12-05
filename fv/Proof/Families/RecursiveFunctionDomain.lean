import Proof.Families.RecursiveEndpointFrames
import Proof.Families.RecursiveTargetSpine
import Proof.Families.RecursivePrefixFrames
import ConLeche.Model.Rules.OpenKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The value telescope of a walked function field's actual arguments. -/
noncomputable def recursiveArgumentTele :
    (base : Nat) → (domains : List ((Nat → V) → V)) → (Nat → V) → TeleS V domains.length
  | _, [], _ => .nil
  | base, D :: domains, σ => .cons (D σ) fun x => recursiveArgumentTele (base+1) domains (setF σ base x)

theorem recursivePiAsTele (base : Nat) (domains : List ((Nat → V) → V))
    (target : (Nat → V) → V) (σ : Nat → V) :
    recursivePi base domains target σ = piTele (recursiveArgumentTele base domains σ)
      (fun values => target (ConLeche.Model.Rules.setFList σ base values)) := by
  induction domains generalizing base σ with
  | nil => rfl
  | cons D domains ih =>
    change piV (D σ) (fun x => recursivePi (base+1) domains target (setF σ base x)) = _
    rw [recursiveArgumentTele,piTele_cons]
    apply piV_congr
    intro x member
    rw [ih]
    rfl

/-- Hole-free argument domains give equivalent argument telescopes at
related frames, including through dependent function arguments. -/
theorem recursiveArgumentTeleEq (R : FrameRel V) (allowed : Nat → Prop) (base : Nat)
    (domains : List ((Nat → V) → V)) (inputs : RecursivePiDomains R allowed base domains)
    (σ τ : Nat → V) (related : R σ τ) :
    TeleEq (recursiveArgumentTele base domains σ) (recursiveArgumentTele base domains τ) := by
  induction domains generalizing R allowed base σ τ with
  | nil => trivial
  | cons D domains ih =>
    obtain ⟨constant,invariant,rest⟩ := inputs
    have same := constant σ τ related
    apply TeleEq_cons.mpr
    refine ⟨same,?_⟩
    intro x member
    exact ih _ _ _ rest _ _ ⟨x,σ,τ,rfl,rfl,related,member,same ▸ member⟩

theorem recursiveArgumentReach (base : Nat) (domains : List ((Nat → V) → V))
    (σ : Nat → V) (values : List V) (fits : FitsS (recursiveArgumentTele base domains σ) values) :
    SpineReach base domains σ (ConLeche.Model.Rules.setFList σ base values) := by
  induction domains generalizing base σ values with
  | nil =>
    have empty : values = [] := List.length_eq_zero_iff.mp fits.length_eq
    subst values
    rfl
  | cons D domains ih =>
    cases values with
    | nil => exact False.elim (Nat.noConfusion fits.length_eq)
    | cons x values =>
      exact ⟨x,fits.1,ih _ _ _ fits.2⟩

/-- A recursive function domain is the Pi telescope over its actual
arguments into the member hole at the resulting indices. -/
theorem recursivePiHoleAsTele (base : Nat) (domains : List ((Nat → V) → V))
    (hole : Nat) (indices : List ((Nat → V) → V)) (σ : Nat → V) (fresh : hole < base) :
    recursivePi base domains (holeAppF hole indices) σ =
      piTele (recursiveArgumentTele base domains σ) (fun values =>
        appList (σ hole) (indices.map (fun index => index (ConLeche.Model.Rules.setFList σ base values)))) := by
  rw [recursivePiAsTele]
  apply piTele_congr
  intro values fits
  change appList (ConLeche.Model.Rules.setFList σ base values hole) _ = _
  rw [ConLeche.Model.Rules.setFList_lt values σ fresh]

theorem setFListAgreesOff (holes : Nat → Prop) (σ τ : Nat → V)
    (agree : ∀ q, ¬ holes q → σ q = τ q) (base : Nat) (values : List V) :
    ∀ q, ¬ holes q → ConLeche.Model.Rules.setFList σ base values q =
      ConLeche.Model.Rules.setFList τ base values q := by
  induction values generalizing σ τ base with
  | nil => exact agree
  | cons x values ih =>
    exact ih _ _ (FrameRel.setF_agree agree base x) (base+1)

theorem RecursiveOpening.functionDomain {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {domain terminal cursor : Expr} {args domains : List Expr}
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (base : Nat) (fresh : params.length < base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    ∃ indices : List ((Nat → V) → V), indices.length = member.numIndices ∧
      (∀ R : FrameRel V, R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1) →
        ∀ index ∈ indices, ConstOnF R index) ∧
      ∀ σ, evalF M φ e σ =
        piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e) σ)
          (fun values => appList (σ params.length)
            (indices.map (fun index => index (ConLeche.Model.Rules.setFList σ base values)))) := by
  intro e
  obtain ⟨indices,count,endpoint,clear⟩ := opening.targetReading injective view target base fresh M φ
  obtain ⟨ds,_,strip,_,_⟩ := opening.targetSpine injective view target
  have spine : (e.stripPis args.length).isSome = true := by rw [strip]; rfl
  refine ⟨indices,count,clear,?_⟩
  intro σ
  rw [recursiveSpineValue M φ args.length base e spine scope,endpoint]
  exact recursivePiHoleAsTele base _ params.length indices σ fresh

/-- A recursive call's argument telescope and index readings can be
chosen independently of the candidate holes. Only its endpoint fibre
reads the member hole. -/
theorem RecursiveOpening.functionDomainAtPrefix {b member ctor Γ params level names}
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
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps prior : List V) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    ∃ indices : List V → List V,
      (∀ values, (indices values).length = member.numIndices) ∧
      ∀ hs, evalF M φ e (blockFrame params.length 1 ps hs prior) =
        piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e)
          (blockFrame params.length 1 ps [] prior))
          (fun values => appList (hs.getD 0 empty) (indices values)) := by
  intro e
  let R : FrameRel V := fun σ τ => ∀ q, ¬ (params.length ≤ q ∧ q < params.length+1) → σ q = τ q
  have agrees : R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1) := fun _ _ h => h
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants injective hit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have withoutHoles : ∀ D ∈ ds, ∀ ρ,
      InvOnF (fun q => ¬ (params.length ≤ q ∧ q < params.length+1)) (fun σ => eval M φ σ ρ D) := by
    intro D mem ρ
    exact (invariant D mem ρ).mono (fun q allowed => allowed.1)
  have inputs := recursiveSpineInputs M φ (fun q => params.length ≤ q ∧ q < params.length+1)
    args.length base e last ds strip withoutHoles (fun q before => by omega) R agrees
  obtain ⟨indices,count,clear,read⟩ := opening.functionDomain injective view target base (by omega) scope M φ
  let frame := blockFrame params.length 1 ps [] prior
  refine ⟨fun values => indices.map (fun index => index (ConLeche.Model.Rules.setFList frame base values)),?_,?_⟩
  · intro values; simpa using count
  · intro hs
    let source := blockFrame params.length 1 ps hs prior
    have same : R source frame := liftRelAgreesOff params.length 1 ps prior (fun _ _ => True)
      source frame ⟨hs,[],trivial,rfl,rfl⟩
    rw [read source]
    have hole : source params.length = hs.getD 0 empty := by
      change blockFrame params.length 1 ps hs prior params.length = _
      rw [blockFrame_hole (Nat.le_refl _) (by omega),Nat.sub_self]
    rw [hole]
    apply piTele_congr_tele (recursiveArgumentTeleEq R (fun _ => True) base _ inputs source frame same)
    intro values fits
    congr 1
    apply List.map_congr_left
    intro index member
    exact clear R agrees index member _ _ (setFListAgreesOff _ source frame same base values)

end VLean.Core.Families
