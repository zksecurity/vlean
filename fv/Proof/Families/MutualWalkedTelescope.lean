import Proof.Families.MutualDomainValue
import Proof.Families.MutualWalkCandidate
import Proof.Families.RecursiveWalkedTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem sameIndex {T : Nat → Type _} (f : ∀ i, T i) {i j : Nat} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

/-- The stored mutual constructor's field telescope is the flat reading
of the actual raw domains extracted by the term certificate. -/
theorem MutualOpening.rawTelescopeValue {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = L.params.length) :
    let T := (c.toConstant.translate names (familyFormals b.numUniverses)).type
    HEq (evalTele M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody L.params.length T))
      (teleOfDom (fun i prior _ => eval M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths
          (cl.domains.getD i (.sort .zero))).eraseFVarTys)
        [] 0 cl.domains.length []) := by
  intro T
  let frame := fun i => ps.getD i empty
  have spine : (T.stripPis (L.params.length+c.numFields)).isSome = true := by rw [opening.stored]; rfl
  have arguments : ∀ a ∈ ConLeche.nestPhs L.params.length, a.looseBVarsBounded 0 = true := by
    intro a mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have parameters : (ConLeche.nestPhs L.params.length).map (eval M φ frame ConLeche.ρ₀) = ps := by
    rw [nestPhs_map_eval]
    have same : frame = ConLeche.Model.crestVal ps [] := by
      funext i
      simp only [frame,ConLeche.Model.crestVal,List.append_nil]
    rw [same]
    exact range_map_crestVal count
  have instantiated := (ConLeche.Sem.evalTele_instPisWith (M := M) (φ := φ) frame
    (ConLeche.nestPhs L.params.length) ConLeche.ρ₀ c.numFields opening.opens arguments
    (by simpa only [nestPhs_length] using spine)).1
  rw [parameters,nestPhs_length] at instantiated
  have bodyClosed := ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (ConLeche.Model.Rules.fvarsBelow_piBody L.params.length
    (ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) closed).fvarsBelow)
  have equal := (evalTele_fvar_irrel (M := M) (φ := φ) ConLeche.σ₀ frame c.numFields
    (pushList ps ConLeche.ρ₀) bodyClosed).trans instantiated.symm
  have scope := (wscoped_instPisWith_phs closed opening.opens).fvarsBelow
  have read := fieldOpeningTelescope (declarationNames names b.recFormals) opening.depths opening.frame M φ ps count scope
  rw [opening.fieldCount] at read
  exact (heq_of_eq equal).trans read

/-- The raw field reading at the declaration's recorded field count. -/
theorem MutualOpening.rawTelescopeEq {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = L.params.length) :
    let T := (c.toConstant.translate names (familyFormals b.numUniverses)).type
    evalTele M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody L.params.length T) =
      teleOfDom (fun i prior _ => eval M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths
          (cl.domains.getD i (.sort .zero))).eraseFVarTys)
        [] 0 c.numFields [] := by
  intro T
  have read := opening.rawTelescopeValue closed M φ ps count
  have size : cl.domains.length = c.numFields := opening.folded.domainLength.trans opening.fieldCount
  have resize := sameIndex (fun k => teleOfDom (fun i prior _ => eval M φ
    (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (cl.domains.getD i (.sort .zero))).eraseFVarTys) [] 0 k []) size
  exact eq_of_heq (read.trans resize)

/-- The normalized fixed-point domain is the checked raw mutual
constructor domain at every fitting prefix of a candidate. Every member
former is read at the candidate's parameters. -/
theorem MutualOpening.normalizedDomainValue {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements G.1 G.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    {j : Nat} {field domain walked : Expr} (hit : cl.domains[j]? = some domain)
    (walk : MutualFieldWalk opening.annotation G b L.params
      (max (arrayFvb cl.fields) (arrayFvb L.prefixVars)) cl.recursiveFields field domain walked)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b names).contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+j) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
      (opening.walkedTerm walked) =
    eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) opening.depths domain) := by
  intro d
  have canonical := opening.candidateUniformValue injective numParams
    (walk.uniform opening.parameterDepthBound) M m.M normalized result isorts agree literals
    φ ps prior X count read
  have domainEq := opening.typedWalkedValue m ag φ formed shared hit walk ps prior fit
  calc
    eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
        (opening.walkedTerm walked) =
      eval m.M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) ConLeche.ρ₀
        (term (declarationNames names b.recFormals)
          (recursiveDepth L.params.length b.members.length opening.depths) walked) := canonical
    _ = eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths walked) := by
      have parameters : d.nP = L.params.length := numParams.symm
      have members : d.k = b.members.length := mutualBlockData_k M b names normalized result isorts
      rw [parameters,members]
      exact evalRecursiveShift _ opening.depths m.M φ L.params.length b.members.length ps _ prior
        (count.trans numParams.symm) walked _
    _ = eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths domain) := domainEq.symm

/-- Normalizing each checked field preserves the whole mutual constructor
telescope on its fitting prefixes. The normalized reading itself is
defined at every frame. -/
theorem MutualOpening.walkedTelescope {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements G.1 G.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b names).contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k)
    (fit : FitsS (teleS m.M φ L.params.length
      (c.toConstant.translate names (familyFormals b.numUniverses)).type) ps) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    TeleEq (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀)
        (piBody L.params.length (c.toConstant.translate names (familyFormals b.numUniverses)).type))
      (teleOfDom (fun i prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
        (opening.walkedTerm (cl.walked.getD i (.sort .zero))))
        (d.toLfp.holes φ ps X) 0 c.numFields []) := by
  intro d
  let T := (c.toConstant.translate names (familyFormals b.numUniverses)).type
  let raw := fun i prior (_ : List V) => eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (cl.domains.getD i (.sort .zero))).eraseFVarTys
  have size : ps.length = L.params.length := count.trans numParams.symm
  have rawEq := opening.rawTelescopeEq closed m.M φ ps size
  have fold := opening.folded
  have domains : cl.domains.length = c.numFields := fold.domainLength.trans opening.fieldCount
  have walks : cl.walked.length = c.numFields := fold.walkedLength.1.trans opening.fieldCount
  have spine : (T.stripPis L.params.length).isSome = true := by
    apply stripPis_isSome_le (Nat.le_add_right _ _)
    rw [opening.stored]; rfl
  apply teleEqOfPrefix
  intro prior bound fits
  have validField : prior.length < cl.fields.length := by rwa [opening.fieldCount]
  have validDomain : prior.length < cl.domains.length := by rwa [domains]
  have validWalk : prior.length < cl.walked.length := by rwa [walks]
  let field := cl.fields[prior.length]
  let domain := cl.domains[prior.length]
  let walked := cl.walked[prior.length]
  have fieldAt : cl.fields[prior.length]? = some field := List.getElem?_eq_getElem validField
  have domainAt : cl.domains[prior.length]? = some domain := List.getElem?_eq_getElem validDomain
  have walkedAt : cl.walked[prior.length]? = some walked := List.getElem?_eq_getElem validWalk
  obtain ⟨walk⟩ := fold.fieldWalkAt prior.length field domain walked fieldAt domainAt walkedAt
  have prefixFit := (prefixFitsEvalTele m.M φ ConLeche.σ₀ (pushList ps ConLeche.ρ₀)
    (piBody L.params.length T) c.numFields prior (Nat.le_of_lt bound)).mp fits
  have wholeFit := fitsS_evalTele_join L.params.length prior.length ConLeche.ρ₀ ps prior spine size fit prefixFit
  have shiftedFit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+prior.length) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior) := by
    rw [translatedShift b names emptyWorld.index opening.shift]
    exact wholeFit
  have normal := opening.normalizedDomainValue injective numParams m ag φ formed shared domainAt walk
    M normalized result isorts agree literals ps prior X count read shiftedFit
  rw [rawEq]
  change teleNth (teleOfDom raw [] 0 c.numFields []) prior.length prior = _
  rw [teleNth_teleOfDom raw [] 0 c.numFields [] prior prior.length bound rfl]
  simp only [Nat.zero_add,List.nil_append]
  have getDomain : cl.domains.getD prior.length (.sort .zero) = domain := by
    rw [List.getD_eq_getElem?_getD,domainAt]; rfl
  have getWalk : cl.walked.getD prior.length (.sort .zero) = walked := by
    rw [List.getD_eq_getElem?_getD,walkedAt]; rfl
  change eval m.M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (cl.domains.getD prior.length (.sort .zero))).eraseFVarTys = _
  rw [getDomain,getWalk]
  exact (eval_erasedEq _ (erasedEq_eraseFVarTys _) _).symm.trans normal.symm

end VLean.Core.Families
