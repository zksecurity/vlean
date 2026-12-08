import Proof.Families.MutualCandidateReading
import Proof.Families.MutualWalkedTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- A fitting walked prefix gives the raw constructor prefix used by
the field typing and recursive endpoint checks. -/
theorem MutualOpening.rawPrefixFit {b L i member ctor cl Γ names}
    (opening : MutualOpening b L i member ctor cl Γ names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (count : ps.length = L.params.length)
    (parameterFit : FitsS (teleS M φ L.params.length
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) ps)
    {U : TeleS V ctor.numFields}
    (same : TeleEq (evalTele M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
      (piBody L.params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type)) U)
    (length : prior.length ≤ ctor.numFields) (fit : TelePrefixFits U prior) :
    FitsS (evalTele M φ ConLeche.σ₀ (L.params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior) := by
  have rawFit := (TeleEq.prefixFits same prior).mpr fit
  have prefixFit := (prefixFitsEvalTele M φ ConLeche.σ₀ (pushList ps ConLeche.ρ₀)
    (piBody L.params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type)
      ctor.numFields prior length).mp rawFit
  have spine : ((ctor.toConstant.translate names (familyFormals b.numUniverses)).type.stripPis L.params.length).isSome = true := by
    apply stripPis_isSome_le (Nat.le_add_right _ _)
    rw [opening.stored]; rfl
  rw [translatedShift b names emptyWorld.index opening.shift]
  exact fitsS_evalTele_join L.params.length prior.length ConLeche.ρ₀ ps prior spine count parameterFit prefixFit

/-- The selected walked domains read the actual constructor telescope
on every fitting prefix of this candidate. -/
theorem MutualCandidateReading.telescope {b L i member ctor cl Γ names}
    {opening : MutualOpening b L i member ctor cl Γ names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normalized : Nat → ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : MutualCandidateReading opening M normalized result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    TeleEq (evalTele reading.model.M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
      (piBody L.params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))
      (teleOfDom (fun k prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (cl.walked.getD k (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 ctor.numFields []) :=
  opening.walkedTelescope injective numParams reading.model reading.agreements φ reading.formed reading.shared
    closed M normalized result isorts reading.away reading.literals ps X count reading.parameters reading.parameterFit

/-- The canonical fixed-point fields and the walked domains have the
same fits at this candidate. -/
theorem MutualCandidateReading.fields {b L i member ctor cl Γ names}
    {opening : MutualOpening b L i member ctor cl Γ names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normalized : Nat → ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : MutualCandidateReading opening M normalized result isorts φ ps X)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (j : Nat) (atCtor : member.ctors[j]? = some ctor) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    TeleEq (d.fields φ i j ps (d.toLfp.holes φ ps X))
      (teleOfDom (fun k prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (cl.walked.getD k (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 (d.nF i j) []) := by
  intro d
  have size := opening.candidateFieldCount normalized result j atCtor isorts M
  have raw := opening.candidateTelescopeTotal injective distinct numParams normalized result j atCtor isorts
    reading.away reading.literals φ ps X count reading.parameters closed
  dsimp only at raw
  rw [raw,size,← numParams]
  exact reading.telescope injective numParams closed count

/-- The candidate's raw field bound transfers to the canonical fields. -/
theorem MutualCandidateReading.smallFields {b L i member ctor cl Γ names}
    {opening : MutualOpening b L i member ctor cl Γ names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normalized : Nat → ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : MutualCandidateReading opening M normalized result isorts φ ps X)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (j : Nat) (atCtor : member.ctors[j]? = some ctor) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    (∃ η, d.w η ≠ 0) → TeleIn (d.w φ) (d.fields φ i j ps (d.toLfp.holes φ ps X)) := by
  intro d positive
  have size := opening.candidateFieldCount normalized result j atCtor isorts M
  have raw := opening.candidateTelescopeTotal injective distinct numParams normalized result j atCtor isorts
    reading.away reading.literals φ ps X count reading.parameters closed
  dsimp only at raw
  rw [raw,size,← numParams]
  exact reading.fieldBounds positive

/-- Accessibility's reached prefix supplies the raw fit needed by the
same candidate's endpoint typing theorem. -/
theorem MutualCandidateReading.prefixFit {b L i member ctor cl Γ names}
    {opening : MutualOpening b L i member ctor cl Γ names}
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {normalized : Nat → ConLeche.Expr} {result : ConLeche.Level} {isorts : List (List ConLeche.Level)}
    {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (reading : MutualCandidateReading opening M normalized result isorts φ ps X)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (count : ps.length = b.numParams) (prior : List V) (length : prior.length ≤ ctor.numFields)
    (fit : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      TelePrefixFits (teleOfDom (fun k pre hs => eval M φ (blockFrame d.nP d.k ps hs pre) ConLeche.ρ₀
        (opening.walkedTerm (cl.walked.getD k (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 ctor.numFields []) prior) :
    FitsS (evalTele reading.model.M φ ConLeche.σ₀ (L.params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior) :=
  opening.rawPrefixFit reading.model.M φ ps prior (count.trans numParams.symm) reading.parameterFit
    (reading.telescope injective numParams closed count) length fit

end VLean.Core.Families
