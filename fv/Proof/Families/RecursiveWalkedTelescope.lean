import Proof.Families.RecursiveRawTelescope
import Proof.Families.RecursiveDomainValue
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.Inductives.GenWalkRun

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- A fitting normalized prefix supplies exactly the raw constructor
fit consumed by the field and recursive endpoint typing lemmas. -/
theorem RecursiveOpening.rawPrefixFit {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (count : ps.length = params.length)
    (parameterFit : FitsS (teleS M φ params.length
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) ps)
    {U : TeleS V ctor.numFields}
    (same : TeleEq (evalTele M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
      (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type)) U)
    (length : prior.length ≤ ctor.numFields) (fit : TelePrefixFits U prior) :
    FitsS (evalTele M φ ConLeche.σ₀ (params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior) := by
  have rawFit := (TeleEq.prefixFits same prior).mpr fit
  have prefixFit := (prefixFitsEvalTele M φ ConLeche.σ₀ (pushList ps ConLeche.ρ₀)
    (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type)
      ctor.numFields prior length).mp rawFit
  have spine : ((ctor.toConstant.translate names (familyFormals b.numUniverses)).type.stripPis params.length).isSome = true := by
    apply stripPis_isSome_le (Nat.le_add_right _ _)
    rw [opening.stored]; rfl
  rw [translatedShift b names emptyWorld.index opening.shift]
  exact fitsS_evalTele_join params.length prior.length ConLeche.ρ₀ ps prior spine count parameterFit prefixFit

/-- Normalizing each checked field preserves the whole constructor
telescope on its fitting prefixes. The normalized reading itself is
defined at every frame, as required by the accessibility producer. -/
theorem RecursiveOpening.walkedTelescope {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (fit : FitsS (teleS m.M φ params.length
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) ps) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    TeleEq (evalTele m.M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
        (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))
      (teleOfDom (fun i prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 ctor.numFields []) := by
  intro d
  let T := (ctor.toConstant.translate names (familyFormals b.numUniverses)).type
  let raw := fun i prior (_ : List V) => eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (opening.fieldDomains.getD i (.sort .zero))).eraseFVarTys
  have size : ps.length = params.length := count.trans numParams.symm
  have rawEq := opening.rawTelescopeEq closed m.M φ ps size
  obtain ⟨motive,recApp,hyps,calls,bit,fold⟩ := opening.walkedCertificate
  have domains : opening.fieldDomains.length = ctor.numFields := fold.domainLength.trans opening.fieldCount
  have walks : opening.walkedDomains.length = ctor.numFields := fold.walkedLength.1.trans opening.fieldCount
  have spine : (T.stripPis params.length).isSome = true := by
    apply stripPis_isSome_le (Nat.le_add_right _ _)
    rw [opening.stored]; rfl
  apply teleEqOfPrefix
  intro prior bound fits
  have validField : prior.length < opening.fields.length := by rwa [opening.fieldCount]
  have validDomain : prior.length < opening.fieldDomains.length := by rwa [domains]
  have validWalk : prior.length < opening.walkedDomains.length := by rwa [walks]
  let field := opening.fields[prior.length]
  let domain := opening.fieldDomains[prior.length]
  let walked := opening.walkedDomains[prior.length]
  have fieldAt : opening.fields[prior.length]? = some field := List.getElem?_eq_getElem validField
  have domainAt : opening.fieldDomains[prior.length]? = some domain := List.getElem?_eq_getElem validDomain
  have walkedAt : opening.walkedDomains[prior.length]? = some walked := List.getElem?_eq_getElem validWalk
  obtain ⟨walk⟩ := fold.fieldWalkAt prior.length field domain walked fieldAt domainAt walkedAt
  have prefixFit := (prefixFitsEvalTele m.M φ ConLeche.σ₀ (pushList ps ConLeche.ρ₀)
    (piBody params.length T) ctor.numFields prior (Nat.le_of_lt bound)).mp fits
  have wholeFit := fitsS_evalTele_join params.length prior.length ConLeche.ρ₀ ps prior spine size fit prefixFit
  have shiftedFit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior) := by
    rw [translatedShift b names emptyWorld.index opening.shift]
    exact wholeFit
  have normalized := opening.normalizedDomainValue injective numParams m ag φ formed shared domainAt walk
    M normal result isorts agree literals ps prior X count read shiftedFit
  rw [rawEq]
  change teleNth (teleOfDom raw [] 0 ctor.numFields []) prior.length prior = _
  rw [teleNth_teleOfDom raw [] 0 ctor.numFields [] prior prior.length bound rfl]
  simp only [Nat.zero_add,List.nil_append]
  have getDomain : opening.fieldDomains.getD prior.length (.sort .zero) = domain := by
    rw [List.getD_eq_getElem?_getD,domainAt]; rfl
  have getWalk : opening.walkedDomains.getD prior.length (.sort .zero) = walked := by
    rw [List.getD_eq_getElem?_getD,walkedAt]; rfl
  change eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (opening.fieldDomains.getD prior.length (.sort .zero))).eraseFVarTys = _
  rw [getDomain,getWalk]
  exact (eval_erasedEq _ (erasedEq_eraseFVarTys _) _).symm.trans normalized.symm

end VLean.Core.Families
