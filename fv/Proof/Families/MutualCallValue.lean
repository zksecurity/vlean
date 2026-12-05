import Proof.Families.MutualHypothesisRead
import Proof.Families.RecursiveCallValue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The value of an actual mutual recursive row's call at a raw valuation
of the constructor's parameters and fields: the lambda over the generated
argument telescope of the target member's recursor at the shared prefix. -/
theorem MutualCallInfo.callValue {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : cl.fields[info.position]? = some info.field)
    (domainHit : cl.domains[info.position]? = some info.domain)
    (recAppliedBound : (apps (recursorHead b info.targetMember) prefixVars).fvb ≤ depth) (fieldsBound : arrayFvb cl.fields ≤ depth)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    (M : ConLeche.Name → List Nat → V)
    (transfer : ∀ x ∈ info.argumentDomains ++ info.indices, ∀ (idx : Nat → Nat) (τ : Nat → V),
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) =
        eval m.M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x))
    (ps fs : List V) (σ : Nat → V) (count : ps.length = L.params.length)
    (raw : argumentValues σ (L.params ++ cl.fields) = ps ++ fs)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted))
        (ps ++ fs.take info.position)) :
    let q := info.generated opening M φ ps fs
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.call) =
      lamTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id
          (apps (recursorHead b info.targetMember) prefixVars))) (q.is values))
          (q.x values)) := by
  intro q
  subst sameParams
  let ns := declarationNames names b.recFormals
  let K := b.members.length
  let idx₀ := recursiveDepth L.params.length K opening.depths
  let sub := ConLeche.nestCanonSub (blockFormerNames b names)
    ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length
  let k := L.params.length+info.position
  let values := ps ++ fs.take info.position
  let base := info.argumentBase opening
  let frame := blockFrame L.params.length K ps [] (fs.take info.position)
  let body : Expr := .app (apps (apps (recursorHead b info.targetMember) prefixVars) info.indices) (apps info.field info.arguments)
  have view : MutualFieldView opening.annotation Γ b L.params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  have fieldValid : info.position < cl.fields.length := (List.getElem?_eq_some_iff.mp fieldHit).1
  have atAll : (cl.paramDomains ++ cl.domains)[k]? = some info.domain := by
    show (cl.paramDomains ++ cl.domains)[L.params.length+info.position]? = _
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact domainHit
  have rawAt : ∀ i x, (L.params ++ cl.fields)[i]? = some x →
      ∃ d A, x = .fvar d A ∧ opening.depths d = i ∧ σ d = (ps ++ fs).getD i empty := by
    intro i x hit
    obtain ⟨d,A,rfl,position⟩ := FieldOpeningAt.position opening.frame hit
    refine ⟨d,A,rfl,position,?_⟩
    have atRaw : (argumentValues σ (L.params ++ cl.fields))[i]? = some (σ d) := by
      rw [argumentValues,List.getElem?_map,hit]; rfl
    rw [raw] at atRaw
    rw [List.getD_eq_getElem?_getD,atRaw]
    rfl
  have prefixAt : ∀ i, i < k → values[i]? = (ps ++ fs)[i]? := by
    intro i before
    simp only [values]
    by_cases left : i < ps.length
    · rw [List.getElem?_append_left left,List.getElem?_append_left left]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_take_of_lt (by simp only [k] at before; omega)]
  have atField := opening.rawTelescope.fieldFormed m (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed
    (by simpa using shared) k info.domain atAll values fit
  have selectedCount : ((L.params ++ cl.fields).take k).length = k := by
    simp only [List.length_take,List.length_append]; omega
  have same := openedValuesSame ((L.params ++ cl.fields).take k) values emptyWorld ConLeche.σ₀ σ
    (fit.length_eq.trans selectedCount.symm)
    (by
      intro i x v hx hv
      have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp hx).1
      have atRaw : (L.params ++ cl.fields)[i]? = some x := by simpa [List.getElem?_take,before] using hx
      obtain ⟨d,A,rfl,_,value⟩ := rawAt i x atRaw
      refine ⟨d,A,rfl,?_⟩
      rw [value,List.getD_eq_getElem?_getD,← prefixAt i before,hv]
      rfl)
    (fun i impossible => impossible.elim)
  rw [closeLamValue ns m.M φ info.callShape σ,
    info.view.opens.annotatedLambdaValue m (agreementsAtFormals (Γ := Γ) ag b.recFormals) atField σ same body]
  obtain ⟨_,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpointOf m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view.opens view.reduces values fit
  have shape := view.opens.argDepths (fun q => opening.minimumDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  have nodup : (info.arguments.map localDepth).Nodup :=
    (orderedOfLocals info.view.order).increasing.imp (fun lt => Nat.ne_of_lt lt)
  have plainDomain : ∀ x ∈ info.argumentDomains, Occurs x (blockHeads b) false :=
    info.view.independentDomains
  have baseBound : L.params.length+K+c.numFields ≤ base := Nat.le_max_left _ _
  have fieldCount := opening.fieldCount
  apply closedEndpointLambda ns sub (nestCanonSubClosed _ _ _) L.params.length M m.M φ
    (fun q => opening.minimumDepth ≤ q) idx₀ (fun _ => True) (L.params.length+K) (Nat.le_add_right _ _)
    (fun _ _ _ _ _ => trivial) (fun _ => True) info.terminal endpoint body
    info.arguments info.argumentDomains idx₀ base frame σ _ shape inputs (by omega)
    (fun q h => (h rfl).elim)
    (by
      intro idx' σ' e _ _ mem
      rw [plainMutualWalkedValue injective L.params.length idx' (plainDomain e mem)]
      exact transfer e (List.mem_append_left _ mem) idx' σ')
    trivial
    (by
      intro q used
      have early := below q used
      refine ⟨?_,?_⟩
      · simp only [idx₀,recursiveDepth]
        split <;> omega
      · change blockFrame L.params.length K ps [] (fs.take info.position)
          (recursiveDepth L.params.length K opening.depths q) = σ q
        rw [recursiveFramePullback L.params.length K ps [] _ count opening.depths q]
        have valid : opening.depths q < (L.params ++ cl.fields).length := by
          simp only [List.length_append]; omega
        obtain ⟨d,A,eq,position,value⟩ := rawAt (opening.depths q) _
          (List.getElem?_eq_getElem valid)
        have dq : d = q := opening.injective position
        subst dq
        rw [value,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,prefixAt _ early])
    (openedEndpointTrue ns m.M φ _ _ σ) nodup
  intro vs idx' source' _ changed _ agreeT _ argValues outside erased
  obtain ⟨keep,indicesAt,argumentsAt⟩ := info.leafValues opening injective rfl M m.M φ
    (fun x mem => transfer x (List.mem_append_right _ mem)) ps fs σ vs idx' source' changed agreeT
    argValues outside erased
  obtain ⟨fd,FA,fieldForm,_,fieldValue⟩ := rawAt (L.params.length+info.position) info.field
    (by rw [List.getElem?_append_right (by omega)]; simpa using fieldHit)
  have fieldBound : info.field.fvb ≤ depth :=
    Nat.le_trans (memberFvbBound (List.mem_of_getElem? fieldHit)) fieldsBound
  have fieldAt : eval m.M φ source' ConLeche.ρ₀ (term ns id info.field) = fs.getD info.position empty := by
    rw [keep _ fieldBound,fieldForm]
    change σ fd = _
    rw [fieldValue]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      show L.params.length+info.position-ps.length = info.position by omega]
  change eval m.M φ source' ConLeche.ρ₀ (term ns id body) = _
  simp only [body]
  generalize apps (recursorHead b info.targetMember) prefixVars = R at recAppliedBound ⊢
  simp only [term,eval_app,apps]
  rw [RecursorProof.translateApps,RecursorProof.translateApps,eval_mkAppN_appList,eval_mkAppN_appList,
    List.map_map,List.map_map,keep _ recAppliedBound,← indicesAt,fieldAt]
  change app _ (appList _ (info.arguments.map (fun x => eval m.M φ source' ConLeche.ρ₀ (term ns id x)))) = _
  rw [argumentsAt]
  rfl

/-- `callValue` with its model transfer read from reference
resolution. -/
theorem MutualCallInfo.callValueOfRefs {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : cl.fields[info.position]? = some info.field)
    (domainHit : cl.domains[info.position]? = some info.domain)
    (recAppliedBound : (apps (recursorHead b info.targetMember) prefixVars).fvb ≤ depth) (fieldsBound : arrayFvb cl.fields ≤ depth)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    (M : ConLeche.Name → List Nat → V) {E₀ : ConLeche.Env} (agree : AgreeOn E₀ M m.M)
    (refs : ∀ x ∈ info.argumentDomains ++ info.indices,
      (term (declarationNames names b.recFormals) id x).constsResolve E₀ = true)
    (ps fs : List V) (σ : Nat → V) (count : ps.length = L.params.length)
    (raw : argumentValues σ (L.params ++ cl.fields) = ps ++ fs)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted))
        (ps ++ fs.take info.position)) :
    let q := info.generated opening M φ ps fs
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.call) =
      lamTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id
          (apps (recursorHead b info.targetMember) prefixVars))) (q.is values))
          (q.x values)) :=
  info.callValue opening injective sameParams annotation minimum fieldHit domainHit recAppliedBound
    fieldsBound m ag φ formed shared M
    (fun x mem idx _ => eval_congr_M agree ConLeche.ρ₀
      ((termResolveReindex _ E₀ idx x).trans (refs x mem)))
    ps fs σ count raw fit

end VLean.Core.Families
