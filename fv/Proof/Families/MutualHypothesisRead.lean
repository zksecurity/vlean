import Proof.Families.MutualCallData
import Proof.Families.MutualEndpointFrames
import Proof.Families.RecursiveHypothesisRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! The actual hypothesis type of a recursive row of a mutual constructor,
read at a raw valuation of the constructor's parameters and fields, is the
Pi over the row's generated argument telescope of its target motive at the
generated indices and the field applied to the arguments. -/

variable {V : Type _} [ConLeche.SetTheory V]

/-- A term free of every member former is unchanged by the walk up to
annotations. -/
theorem plainMutualWalkedValue {b : Block} {names : Names}
    (injective : Function.Injective names.constant) (p : Nat) (idx : Nat → Nat)
    {e : Expr} (absent : Occurs e (blockHeads b) false)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (τ : Nat → V) :
    eval M φ τ ConLeche.ρ₀ (walkedAt (declarationNames names b.recFormals)
      (ConLeche.nestCanonSub (blockFormerNames b names)
        ((familyFormals b.numUniverses).map ConLeche.Level.param) p) p idx e) =
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx e) := by
  let ns := declarationNames names b.recFormals
  have clear : ((term ns idx e).eraseFVarTys).nestOcc (blockFormerNames b names) 0 0 = false := by
    have h := (occursAfterErase (memberNames ns (blockHeads b)) _).trans
      (occurrenceAtRoot ns injective idx absent)
    rw [memberNames_blockHeads] at h
    exact h
  unfold walkedAt
  rw [plainDomainUnchanged _ _ _ clear]
  exact (eval_erasedEq τ (erasedEq_eraseFVarTys _) ConLeche.ρ₀).symm

/-- The leaf alignment shared by Pi and lambda readings of a mutual
recursive row: locals below the argument depths keep their values, the
actual indices read as the generated indices, and the arguments read as
the generated values. -/
theorem MutualCallInfo.leafValues {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (sameParams : params = L.params)
    (M M' : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (transfer : ∀ x ∈ info.indices, ∀ (idx : Nat → Nat) (τ : Nat → V),
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) =
        eval M' φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x))
    (ps fs : List V) (σ : Nat → V) (vs : List V) (idx' : Nat → Nat) (source' : Nat → V)
    (changed : ∀ d, idx' d ≠ recursiveDepth L.params.length b.members.length opening.depths d →
      opening.minimumDepth ≤ d)
    (agreeT : ∀ d, usesLocal d info.terminal = true →
      ConLeche.Model.Rules.setFList (blockFrame L.params.length b.members.length ps [] (fs.take info.position))
        (info.argumentBase opening) vs (idx' d) = source' d)
    (argValues : argumentValues source' info.arguments = vs)
    (outside : ∀ d, d ∉ info.arguments.map localDepth → source' d = σ d)
    (erased : ConLeche.Expr.ErasedEq
      (openRestE (opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal))
        (info.argumentBase opening) info.arguments.length)
      (walkedAt (declarationNames names b.recFormals)
        (ConLeche.nestCanonSub (blockFormerNames b names)
          ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length)
        L.params.length idx' info.terminal)) :
    let q := info.generated opening M φ ps fs
    let ns := declarationNames names b.recFormals
    (∀ e : Expr, e.fvb ≤ depth →
      eval M' φ source' ConLeche.ρ₀ (term ns id e) = eval M' φ σ ConLeche.ρ₀ (term ns id e)) ∧
    info.indices.map (fun x => eval M' φ source' ConLeche.ρ₀ (term ns id x)) = q.is vs ∧
    info.arguments.map (fun x => eval M' φ source' ConLeche.ρ₀ (term ns id x)) = vs := by
  intro q ns
  subst sameParams
  let idx₀ := recursiveDepth L.params.length b.members.length opening.depths
  let base := info.argumentBase opening
  let frame := blockFrame L.params.length b.members.length ps [] (fs.take info.position)
  obtain ⟨tail,form,_,absent⟩ := IndApp.memberTail info.memberAt info.result
  have tailEq : tail = info.indices := by
    have := form.symm.trans info.target
    exact List.append_cancel_left (appsConstInj _ _ this)
  subst tailEq
  have paramLocal : ∀ q, ∀ x ∈ L.params, usesLocal q x = true → idx' q = idx₀ q := by
    intro q x mem used
    apply Classical.byContradiction
    intro different
    have far := changed q different
    have near := Nat.lt_of_lt_of_le (usesLocalBelow q x used)
      (Nat.le_trans (memberFvbBound mem) opening.parameterDepthBound)
    change q < max (arrayFvb cl.fields) (arrayFvb L.prefixVars) at near
    change max (arrayFvb cl.fields) (arrayFvb L.prefixVars) ≤ q at far
    omega
  have canonical : L.params.map (fun x => (term ns idx' x).eraseFVarTys) = ConLeche.nestPhs L.params.length := by
    rw [← FieldOpeningAt.parametersCanonicalK opening.frame b.members.length]
    apply List.map_congr_left
    intro x member
    apply termErasedCongr
    intro q used
    exact paramLocal q x member used
  refine ⟨?_,?_,?_⟩
  · intro e bound
    apply evalUsesLocal ns id M' φ e
    intro q used
    apply outside q
    intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have := localsAfterDepth info.view.order hx
    have := usesLocalBelow _ e used
    omega
  · let τ := ConLeche.Model.Rules.setFList frame base vs
    obtain ⟨hole,application⟩ := walkedMemberApplication (tail := info.indices) names idx' info.memberAt canonical
    have values' := erasedArgsValues M φ τ _ hole (.sort .zero) _
      (erased.trans (by
        rw [form,application]
        exact ConLeche.Expr.ErasedEq.rfl _))
    change _ = (openRestE (opening.walkedTerm
      (closeArguments info.arguments info.argumentDomains info.terminal)) base info.arguments.length).getAppArgs.map
        (fun index => evalF M φ index τ)
    rw [values',List.map_map]
    apply List.map_congr_left
    intro x mem
    simp only [Function.comp]
    rw [plainMutualWalkedValue injective L.params.length idx' (absent x mem),
      transfer x mem idx' τ,termReindexValue ns idx' M' φ τ x]
    symm
    apply evalUsesLocal ns id M' φ x
    intro d used
    apply agreeT d
    rw [form]
    exact appsUses d _ _ (Or.inr ⟨x,List.mem_append_right _ mem,used⟩)
  · rw [← argValues]
    apply List.map_congr_left
    intro x mem
    rw [(orderedOfLocals info.view.order).locals x mem]
    rfl

/-- The value of an actual mutual recursive row's hypothesis type at a raw
valuation of the constructor's parameters and fields. -/
theorem MutualCallInfo.hypothesisValue {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : cl.fields[info.position]? = some info.field)
    (domainHit : cl.domains[info.position]? = some info.domain)
    (motiveBound : info.motive.fvb ≤ depth) (fieldsBound : arrayFvb cl.fields ≤ depth)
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
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.hypothesisType) =
      piTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.motive)) (q.is values))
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
  let body : Expr := .app (apps info.motive info.indices) (apps info.field info.arguments)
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
  rw [closePiValue ns m.M φ info.hypothesisShape σ,
    info.view.opens.annotatedPiValue m (agreementsAtFormals (Γ := Γ) ag b.recFormals) atField σ same body]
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
  apply closedEndpointPi ns sub (nestCanonSubClosed _ _ _) L.params.length M m.M φ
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
  simp only [body,term,eval_app,apps]
  rw [RecursorProof.translateApps,RecursorProof.translateApps,eval_mkAppN_appList,eval_mkAppN_appList,
    List.map_map,List.map_map,keep info.motive motiveBound,← indicesAt,fieldAt]
  change app _ (appList _ (info.arguments.map (fun x => eval m.M φ source' ConLeche.ρ₀ (term ns id x)))) = _
  rw [argumentsAt]
  rfl

/-- `hypothesisValue` with its model transfer read from reference
resolution. -/
theorem MutualCallInfo.hypothesisValueOfRefs {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : cl.fields[info.position]? = some info.field)
    (domainHit : cl.domains[info.position]? = some info.domain)
    (motiveBound : info.motive.fvb ≤ depth) (fieldsBound : arrayFvb cl.fields ≤ depth)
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
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.hypothesisType) =
      piTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.motive)) (q.is values))
          (q.x values)) :=
  info.hypothesisValue opening injective sameParams annotation minimum fieldHit domainHit motiveBound
    fieldsBound m ag φ formed shared M
    (fun x mem idx _ => eval_congr_M agree ConLeche.ρ₀
      ((termResolveReindex _ E₀ idx x).trans (refs x mem)))
    ps fs σ count raw fit

end VLean.Core.Families
