import Proof.Families.RecursiveEndpointFrames
import Proof.Families.RecursiveCandidateRead
import Proof.Families.RecursivePrefixFrames
import Proof.Families.RecursiveCandidateTotal

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Typing a constructor at one sized candidate. These are retained
facts from the existing staged candidate model, before its fields are
used to produce an accessibility bound. -/
structure RecursiveCandidateReading {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) where
  environment : ConLeche.Env
  model : EnvModel V environment
  agreements : CoreSoundness.Agreements Γ.1 Γ.2 names environment
  formed : FormedAt model.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted
  shared : SharedLocals model.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params
  away : ∀ c, [names.constant member.former.index].contains c = false → M c = model.M c
  literals : ∀ c ∈ ConLeche.litGuardNames, M c = model.M c
  parameters : appList (model.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
    (BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.holeVal φ ps X 0
  parameterFit : FitsS (teleS model.M φ params.length
    (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) ps
  fieldBounds : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    d.w φ ≠ 0 → TeleIn (d.w φ)
      (evalTele model.M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
        (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))

theorem RecursiveCandidateReading.telescope {b member ctor Γ params level names}
    {opening : RecursiveOpening b member ctor Γ params level names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normal : ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : RecursiveCandidateReading opening M normal result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    TeleEq (evalTele reading.model.M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
      (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))
      (teleOfDom (fun i prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 ctor.numFields []) :=
  opening.walkedTelescope injective numParams reading.model reading.agreements φ reading.formed reading.shared
    closed M normal result isorts reading.away reading.literals ps X count reading.parameters reading.parameterFit

theorem RecursiveCandidateReading.fields {b member ctor Γ params level names}
    {opening : RecursiveOpening b member ctor Γ params level names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normal : ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : RecursiveCandidateReading opening M normal result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (j : Nat) (atCtor : member.ctors[j]? = some ctor) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    TeleEq (d.fields φ 0 j ps (d.toLfp.holes φ ps X))
      (teleOfDom (fun i prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 (d.nF 0 j) []) := by
  intro d
  have hit : blkCtor (singleBlock b member names normal result) 0 j =
      (ctor.toConstant.translate names (familyFormals b.numUniverses),ctor.numFields) := by
    simp [singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  have size : d.nF 0 j = ctor.numFields := congrArg (fun entry => entry.2) hit
  have raw := opening.candidateTelescopeTotal injective numParams normal result j atCtor isorts
    reading.away reading.literals φ ps X count reading.parameters closed
  dsimp only at raw
  rw [raw,size,← numParams]
  exact reading.telescope injective numParams closed count

theorem RecursiveCandidateReading.smallFields {b member ctor Γ params level names}
    {opening : RecursiveOpening b member ctor Γ params level names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normal : ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : RecursiveCandidateReading opening M normal result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (j : Nat) (atCtor : member.ctors[j]? = some ctor) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    d.w φ ≠ 0 → TeleIn (d.w φ) (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) := by
  intro d nz
  have hit : blkCtor (singleBlock b member names normal result) 0 j =
      (ctor.toConstant.translate names (familyFormals b.numUniverses),ctor.numFields) := by
    simp [singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  have size : d.nF 0 j = ctor.numFields := congrArg (fun entry => entry.2) hit
  have raw := opening.candidateTelescopeTotal injective numParams normal result j atCtor isorts
    reading.away reading.literals φ ps X count reading.parameters closed
  dsimp only at raw
  rw [raw,size,← numParams]
  exact reading.fieldBounds nz

/-- A normalized prefix reached by accessibility supplies the checked
raw fit for this candidate's endpoint typing proof. -/
theorem RecursiveCandidateReading.prefixFit {b member ctor Γ params level names}
    {opening : RecursiveOpening b member ctor Γ params level names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normal : ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : RecursiveCandidateReading opening M normal result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (prior : List V) (length : prior.length ≤ ctor.numFields)
    (fit : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      TelePrefixFits (teleOfDom (fun i pre hs => eval M φ (blockFrame d.nP d.k ps hs pre) ConLeche.ρ₀
        (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 ctor.numFields []) prior) :
    FitsS (evalTele reading.model.M φ ConLeche.σ₀ (params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior) :=
  opening.rawPrefixFit reading.model.M φ ps prior (count.trans numParams.symm) reading.parameterFit
    (reading.telescope injective numParams closed count) length fit

/-- Both endpoints of the recursive accessibility relation are typed
in their own candidate models. The same walked domains determine the
outer field prefix and the function-field argument frames. -/
theorem RecursiveOpening.endpointsTyped {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).w φ) 1
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.idx φ ps) X →
      Nonempty (RecursiveCandidateReading opening M normal result isorts φ ps X))
    {i : Nat} (bound : i < ctor.numFields)
    {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : opening.fieldDomains[i]? = some domain)
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args argDomains cursor)
    (uniform : Uniform terminal [recursiveFamily b member] params (universes b.numUniverses b.large.toNat))
    (base : Nat) (later : params.length+1+i ≤ base) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let Dom := fun i => evalF M φ (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
    let R := underTeleF Dom (d.nP+d.k) 0 i (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ σ τ, recursiveUnder base (recursiveSpineDomains M φ args.length base W) R σ τ →
      IsTy (evalF M φ (openRestE W base args.length) σ) ∧
      IsTy (evalF M φ (openRestE W base args.length) τ) := by
  intro d Dom R W
  have symmetric : R.Symm := underTeleFSymm Dom (d.nP+d.k) 0 i _
    (liftRelSymm d.nP d.k ps [] (d.toLfp.accRel φ ps) (fun _ _ h => d.toLfp.accRel_symm h))
  have left : ∀ σ₀ τ₀, R σ₀ τ₀ → ∀ σ,
      SpineReach base (recursiveSpineDomains M φ args.length base W) σ₀ σ →
        IsTy (evalF M φ (openRestE W base args.length) σ) := by
    intro σ₀ τ₀ relation σ reach
    obtain ⟨X,prior,sized,length,frame,prefixFit⟩ := underTeleFCandidatePrefix d.toLfp φ ps Dom
      ctor.numFields i (Nat.le_of_lt bound) σ₀ τ₀ relation
    obtain ⟨reading⟩ := candidates X sized
    have fit := reading.prefixFit injective numParams closed count prior (by omega) prefixFit
    rw [length] at fit
    rw [frame] at reach
    exact opening.endpointFramesTyped injective numParams reading.model reading.agreements φ reading.formed
      reading.shared hit view uniform M normal result isorts reading.away reading.literals
      ps prior X count reading.parameters fit base later σ reach
  apply recursiveUnderTyped R base _ _ left
  intro σ₀ τ₀ relation τ reach
  exact left τ₀ σ₀ (symmetric σ₀ τ₀ relation) τ reach

end VLean.Core.Families
