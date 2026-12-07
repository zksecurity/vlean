import Proof.Families.MutualWalkData
import Proof.Families.MutualCrest
import Proof.Families.MutualWalkCandidate
import Proof.Families.RecursiveSelectedAccess

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- A translation whose locals avoid a range of levels mentions none of them. -/
theorem termRangeClear (n : Names) (idx : Nat → Nat) (lo hi : Nat)
    (clear : ∀ d, ¬ (lo ≤ idx d ∧ idx d < hi)) (e : Expr) :
    (term n idx e).nestOcc [] lo hi = false := by
  induction e with
  | fvar d A _ =>
    have := clear d
    simp only [term,ConLeche.Expr.nestOcc]
    simp only [decide_eq_false_iff_not]
    omega
  | _ => simp_all [term,ConLeche.Expr.nestOcc]

/-- Canonical parameter replacement turns an endpoint targeting member
`t` into the hole of `t` applied to family-free indices that read no
member hole. -/
theorem IndApp.mutualHoleTarget {b : Block} {params : List Expr} {endpoint : Expr} {count t : Nat}
    (application : IndApp endpoint (blockHeads b) t (universes b.numUniverses b.large.toNat) params count)
    (names : Names) (injective : Function.Injective names.constant)
    (distinct : (b.members.map (·.former.index)).Nodup) (idx : Nat → Nat)
    (clear : ∀ d, ¬ (params.length ≤ idx d ∧ idx d < params.length + b.members.length))
    (parameters : params.map (fun p => (term (declarationNames names b.recFormals) idx p).eraseFVarTys) =
      ConLeche.nestPhs params.length) :
    t < b.members.length ∧ ∃ indices : List ConLeche.Expr, indices.length = count ∧
      ((term (declarationNames names b.recFormals) idx endpoint).eraseFVarTys).replaceApps
        (ConLeche.nestCanonSub (blockFormerNames b names)
          ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length) 0 params.length =
        ConLeche.Expr.mkAppN (.fvar (params.length + t) (.sort .zero)) indices ∧
      ∀ a ∈ indices, a.nestOcc [] params.length (params.length + b.members.length) = false := by
  cases application
  rename_i args slot vs targetGet spine arguments length
  have hit := lookupExpr targetGet
  simp only [blockHeads,List.getElem?_map] at hit
  obtain ⟨target,memberAt,ceq⟩ := Option.map_eq_some_iff.mp hit
  simp only [recursiveFamily,Expr.const.injEq] at ceq
  obtain ⟨rfl,-⟩ := ceq
  have lt : t < b.members.length := (List.getElem?_eq_some_iff.mp memberAt).1
  obtain ⟨tail,argsAt,absent⟩ := IndArgs.extendsParams arguments
  have form : endpoint = apps (recursiveFamily b target) (params ++ tail) := by
    simpa only [argsAt,apps,recursiveFamily] using LiftProof.spineForm spine
  have countTail : tail.length = count := by rw [argsAt,List.length_append] at length; omega
  let ns := declarationNames names b.recFormals
  let tr := fun e => (term ns idx e).eraseFVarTys
  let levels := (familyFormals b.numUniverses).map ConLeche.Level.param
  let substitute := ConLeche.nestCanonSub (blockFormerNames b names) levels params.length
  have unchanged : (tail.map tr).map (fun a => a.replaceApps substitute 0 params.length) = tail.map tr := by
    have every : ∀ a ∈ tail.map tr, a.replaceApps substitute 0 params.length = a := by
      intro a mem
      obtain ⟨e,memberAt,rfl⟩ := List.mem_map.mp mem
      apply plainDomainUnchanged
      have h := occurrenceAtRoot ns injective idx (absent e memberAt)
      rw [memberNames_blockHeads] at h
      exact (occursAfterErase _ _).trans h
    calc
      _ = (tail.map tr).map id := List.map_congr_left every
      _ = _ := by simp
  have replaced : substitute (names.constant target.former.index) levels =
      some (.fvar (params.length + t) (.sort .zero)) := by
    change ConLeche.nestCanonSub (blockFormerNames b names) levels params.length
      (names.constant target.former.index) levels = _
    simp only [ConLeche.nestCanonSub,beq_self_eq_true,ite_true]
    change (List.findIdx? (· == names.constant target.former.index) (blockFormerNames b names)).map _ = _
    rw [formerPosition memberAt injective distinct]
    rfl
  have placeholders : (ConLeche.Expr.mkAppN (.const (names.constant target.former.index) levels)
      (ConLeche.nestPhs params.length)).phApp? 0 params.length =
      some (names.constant target.former.index,levels) := by
    apply phApp?_mkAppN_params _ _ (nestPhs_length _)
    intro i x atIndex
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [nestPhs_length] at bound
    exact ⟨_,by simpa using Option.some.inj (atIndex.symm.trans (nestPhs_getElem? bound))⟩
  refine ⟨lt,tail.map tr,by simpa using countTail,?_,?_⟩
  · rw [form]
    unfold apps
    rw [RecursorProof.translateApps,eraseApplication,List.map_map,List.map_append]
    change (ConLeche.Expr.mkAppN (.const (names.constant target.former.index)
      ((universes b.numUniverses b.large.toNat).map (level ns)))
      (params.map tr ++ tail.map tr)).replaceApps substitute 0 params.length = _
    rw [selectedFormals b names,parameters,ConLeche.Expr.replaceApps_mkAppN_hit replaced placeholders,unchanged]
  · intro a mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    rw [erasedMention]
    exact termRangeClear ns idx _ _ clear e

/-- The complete walked function-field spine of a mutual constructor ends
in the hole of its target member, with that member's index arity. -/
theorem MutualOpening.targetSpine {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {depth : Nat} (earlier : arrayFvb L.params ≤ depth)
    {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params depth domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count) :
    t < b.members.length ∧ ∃ ds indices,
      (opening.walkedTerm (closeArguments args domains terminal)).stripPis args.length =
        some (ds,ConLeche.Expr.mkAppN (.fvar (L.params.length + t) (.sort .zero)) indices) ∧
      indices.length = count ∧
      ∀ a ∈ indices, a.nestOcc [] L.params.length (L.params.length + b.members.length) = false := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth L.params.length b.members.length opening.depths
  have locals : ∀ x ∈ args, ∃ d A, x = .fvar d A := fun x mem =>
    ⟨localDepth x,localDomain x,(orderedOfLocals view.order).locals x mem⟩
  have parameters : ∀ d A, .fvar d A ∈ args → ∀ p ∈ L.params, usesLocal d p = false := by
    intro d A mem p parameter
    have later := localsAfterDepth view.order mem
    change depth ≤ d at later
    exact localClearAbove p d (Nat.le_trans (memberFvbBound parameter) (Nat.le_trans earlier later))
  obtain ⟨endpoint,spine,application⟩ := closeArgumentsTarget args domains locals
    (OpensWith.domainLength view.opens) target parameters
  obtain ⟨ds,strip⟩ := PiTail.translated spine ns idx
  have transformed := replaceRawFields
    (f := ConLeche.nestCanonSub (blockFormerNames b names)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length) (p := L.params.length) strip
  obtain ⟨lt,indices,count,hit,clear⟩ := IndApp.mutualHoleTarget application names injective distinct idx
    (recursiveDepthNoHole L.params.length b.members.length opening.depths)
    (FieldOpeningAt.parametersCanonicalK opening.frame b.members.length)
  rw [hit] at transformed
  exact ⟨lt,_,indices,transformed,count,clear⟩

/-- Opening the argument Pis preserves the target hole, arity and the
absence of a range of holes from the result index expressions. -/
theorem openRestRangeTarget (hole lo hi : Nat) :
    ∀ count base e domains indices, e.stripPis count =
        some (domains,ConLeche.Expr.mkAppN (.fvar hole (.sort .zero)) indices) →
      (∀ a ∈ indices, a.nestOcc [] lo hi = false) → hi ≤ base →
      ∃ output, openRestE e base count = ConLeche.Expr.mkAppN (.fvar hole (.sort .zero)) output ∧
        output.length = indices.length ∧
        ∀ a ∈ output, a.nestOcc [] lo hi = false := by
  intro count
  induction count with
  | zero =>
    intro base e domains indices strip clear fresh
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj strip)
    exact ⟨indices,rfl,rfl,clear⟩
  | succ count ih =>
    intro base e domains indices strip clear fresh
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ds,last⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      obtain ⟨after,opened,_⟩ := ConLeche.stripPis_instantiate1_full
        (v := .fvar base A) count 0 rest
      rw [instantiateApplication] at opened
      simp only [Nat.zero_add] at opened
      have clean : ∀ a ∈ indices.map (fun a => a.instantiate1 (.fvar base A) count),
          a.nestOcc [] lo hi = false := by
        intro a mem
        obtain ⟨a,atIndex,rfl⟩ := List.mem_map.mp mem
        apply nestOccInstantiateClear a (.fvar base A) lo hi count (clear a atIndex)
        simp only [ConLeche.Expr.nestOcc]
        simp; omega
      obtain ⟨output,endpoint,length,absent⟩ := ih (base+1) _ after _ opened clean (by omega)
      exact ⟨output,endpoint,by simpa using length,absent⟩

/-- After opening the selected function-field arguments, its endpoint
reads as the hole of the target member, with index readings constant
along every relation that agrees away from the member holes. -/
theorem MutualOpening.targetReading {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {depth : Nat} (earlier : arrayFvb L.params ≤ depth)
    {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params depth domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count)
    (base : Nat) (fresh : L.params.length + b.members.length ≤ base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    ∃ indices : List ((Nat → V) → V), indices.length = count ∧
      evalF M φ (openRestE (opening.walkedTerm (closeArguments args domains terminal)) base args.length) =
        holeAppF (L.params.length + t) indices ∧
      ∀ R : FrameRel V, R.AgreesOff (fun q => L.params.length ≤ q ∧ q < L.params.length + b.members.length) →
        ∀ e ∈ indices, ConstOnF R e := by
  obtain ⟨_,ds,indices,strip,count,clear⟩ := opening.targetSpine injective distinct earlier view target
  obtain ⟨output,endpoint,length,absent⟩ := openRestRangeTarget (L.params.length + t) L.params.length
    (L.params.length + b.members.length) args.length base _ ds indices strip clear fresh
  refine ⟨output.map (evalF M φ),by simpa using length.trans count,?_,?_⟩
  · rw [endpoint]
    funext σ
    simp only [evalF,eval_mkAppN_appList,eval_fvar,holeAppF,List.map_map]
    rfl
  · intro R agree e mem
    obtain ⟨a,atIndex,rfl⟩ := List.mem_map.mp mem
    exact constOnF_of_nestOcc agree (absent a atIndex)

/-- A family-free walked expression reads no member hole. -/
theorem MutualOpening.absentInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) {walked : Expr}
    (absent : Occurs walked (blockHeads b) false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    InvOnF (fun q => ¬ (L.params.length ≤ q ∧ q < L.params.length + b.members.length))
      (evalF M φ (opening.walkedTerm walked)) := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth L.params.length b.members.length opening.depths
  have rawClear : (term ns idx walked).nestOcc (blockFormerNames b names) 0 0 = false := by
    have h := occurrenceAtRoot ns injective idx absent
    rwa [memberNames_blockHeads] at h
  have erasedClear : ((term ns idx walked).eraseFVarTys).nestOcc (blockFormerNames b names) 0 0 = false :=
    (occursAfterErase _ _).trans rawClear
  unfold MutualOpening.walkedTerm
  rw [plainDomainUnchanged _ _ _ erasedClear]
  intro σ τ agree
  change eval M φ σ ConLeche.ρ₀ (term ns idx walked).eraseFVarTys =
    eval M φ τ ConLeche.ρ₀ (term ns idx walked).eraseFVarTys
  rw [← eval_erasedEq σ (erasedEq_eraseFVarTys _) ConLeche.ρ₀,
    ← eval_erasedEq τ (erasedEq_eraseFVarTys _) ConLeche.ρ₀]
  exact evalUsesLocal ns idx M φ walked σ τ
    (fun d _ => agree _ (recursiveDepthNoHole L.params.length b.members.length opening.depths d)) ConLeche.ρ₀

/-- A selected recursive mutual field has one support bound. Its actual
Pi domains are hole-free, its endpoint is the hole of its target member,
and endpoint typing is used only along reached argument frames. -/
theorem MutualOpening.recursiveAccessible {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {depth : Nat} (earlier : arrayFvb L.params ≤ depth) {j : Nat}
    {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params depth domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count)
    (hit : cl.walked[j]? = some (closeArguments args domains terminal))
    (base : Nat) (later : L.params.length + b.members.length + j ≤ base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) (Q : Nat → Nat → Prop) (R : FrameRel V)
    (agree : R.AgreesOff (fun q => L.params.length ≤ q ∧ q < L.params.length + b.members.length))
    (levels : ∀ q arity, Q q arity → q < base)
    (admissible : Q (L.params.length + t) count)
    (pointFree : w ≠ 0 → PtFreeOnF Q R)
    (typed : let e := opening.walkedTerm (closeArguments args domains terminal)
      ∀ σ τ, recursiveUnder base (recursiveSpineDomains M φ args.length base e) R σ τ →
        IsTy (evalF M φ (openRestE e base args.length) σ) ∧
        IsTy (evalF M φ (openRestE e base args.length) τ)) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    AccOnF w Q R (recursiveSpineBound M φ w base args.length e) (evalF M φ e) ∧
      SizeOnF w R (recursiveSpineBound M φ w base args.length e) := by
  intro e
  let holes := fun q => L.params.length ≤ q ∧ q < L.params.length + b.members.length
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants injective hit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have withoutHoles : ∀ D ∈ ds, ∀ ρ, InvOnF (fun q => ¬ holes q) (fun σ => eval M φ σ ρ D) := by
    intro D mem ρ
    exact (invariant D mem ρ).mono (fun q allowed => allowed.1)
  have inputs := recursiveSpineInputs M φ holes args.length base e last ds strip withoutHoles
    (fun q before => by simp only [holes]; omega) R agree
  obtain ⟨indices,length,endpoint,clear⟩ := opening.targetReading injective distinct earlier view target
    base (by omega) M φ
  have piInputs : RecursivePiInputs R (fun _ => True) base (recursiveSpineDomains M φ args.length base e)
      (holeAppF (L.params.length + t) indices) := by
    rw [← endpoint]
    exact recursivePiInputsOfEndpoint R (fun _ => True) base _ _ inputs typed
  obtain ⟨access,size,_,_⟩ := recursiveFunctionAccessible w base Q R (fun _ => True)
    (recursiveSpineDomains M φ args.length base e) (L.params.length + t) indices piInputs levels
    (length.symm ▸ admissible)
    (clear _ (recursiveUnderAgreesOff base _ R _ agree)) pointFree
  have spine : (e.stripPis args.length).isSome = true := by rw [strip]; rfl
  rw [recursiveSpineSupport M φ w args.length base e spine,
    recursiveSpineValue M φ args.length base e spine scope,endpoint]
  exact ⟨access,size⟩

/-! ## Selected walks and the whole constructor telescope -/

def MutualOpening.minimumDepth {b L i member c cl G names}
    (_ : MutualOpening b L i member c cl G names) : Nat :=
  max (arrayFvb cl.fields) (arrayFvb L.prefixVars)

theorem MutualOpening.domainLength {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) : cl.domains.length = c.numFields :=
  opening.folded.domainLength.trans opening.fieldCount

theorem MutualOpening.walkedLength {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) : cl.walked.length = c.numFields :=
  opening.folded.walkedLength.1.trans opening.fieldCount

theorem MutualOpening.selectWalkExists {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) (j : Nat) (bound : j < c.numFields) :
    Nonempty (MutualFieldWalk opening.annotation G b L.params opening.minimumDepth cl.recursiveFields
      (cl.fields.getD j (.sort .zero)) (cl.domains.getD j (.sort .zero)) (cl.walked.getD j (.sort .zero))) := by
  have fieldAt := List.getElem?_eq_getElem (show j < cl.fields.length by rwa [opening.fieldCount])
  have domainAt := List.getElem?_eq_getElem (show j < cl.domains.length by rwa [opening.domainLength])
  have walkedAt := List.getElem?_eq_getElem (show j < cl.walked.length by rwa [opening.walkedLength])
  have recorded := opening.folded.fieldWalkAt j _ _ _ fieldAt domainAt walkedAt
  simpa only [MutualOpening.minimumDepth,List.getD_eq_getElem?_getD,fieldAt,domainAt,walkedAt,Option.getD_some] using recorded

noncomputable def MutualOpening.selectWalk {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) (j : Nat) (bound : j < c.numFields) :
    MutualFieldWalk opening.annotation G b L.params opening.minimumDepth cl.recursiveFields
      (cl.fields.getD j (.sort .zero)) (cl.domains.getD j (.sort .zero)) (cl.walked.getD j (.sort .zero)) :=
  Classical.choice (opening.selectWalkExists j bound)

/-- Argument binders are opened beyond the parameters, every member hole,
the current constructor prefix and every free local of the walked term. -/
def MutualOpening.argumentBase {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names) (j : Nat) : Nat :=
  max (L.params.length + b.members.length + j)
    (opening.walkedTerm (cl.walked.getD j (.sort .zero))).fvarRange

noncomputable def MutualOpening.selectedBound {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w j : Nat) : (Nat → V) → V :=
  if bound : j < c.numFields then
    (opening.selectWalk j bound).support M φ w (opening.argumentBase j)
      (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
  else fun _ => empty

theorem MutualOpening.selectedBoundInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w j : Nat) :
    InvOnF (RecursiveBoundLevels L.params.length b.members.length
      (ordinaryField cl.fields cl.recursiveFields) j) (opening.selectedBound M φ w j) := by
  unfold MutualOpening.selectedBound
  split
  next bound =>
    have hit : cl.walked[j]? = some (cl.walked.getD j (.sort .zero)) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.walkedLength])]
      rfl
    exact MutualFieldWalk.supportInvariant opening injective hit (opening.selectWalk j bound) _
      (Nat.le_max_left _ _) M φ w
  next => exact InvOnF.const _ _

theorem MutualOpening.selectedDomainInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (j : Nat)
    (ordinary : ordinaryField cl.fields cl.recursiveFields j = true) :
    InvOnF (RecursiveBoundLevels L.params.length b.members.length
      (ordinaryField cl.fields cl.recursiveFields) j)
      (evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))) := by
  cases atIndex : cl.walked[j]? with
  | some W =>
    rw [List.getD_eq_getElem?_getD,atIndex]
    exact opening.ordinaryInvariant injective atIndex ordinary M φ
  | none =>
    rw [List.getD_eq_getElem?_getD,atIndex]
    exact InvOnF.const _ _

/-- Endpoint typing of every recursive walked field, along the relation
reached at its constructor prefix. This is the untrusted proof input
that candidate models discharge. -/
def MutualOpening.EndpointsTyped {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (R : Nat → FrameRel V) : Prop :=
  ∀ (j : Nat), j < c.numFields →
    ∀ {domain terminal cursor : Expr} {args argDomains : List Expr},
      cl.domains[j]? = some domain →
      MutualFieldView opening.annotation G b L.params opening.minimumDepth domain terminal args argDomains cursor →
      cl.walked[j]? = some (closeArguments args argDomains terminal) →
      Uniform terminal (blockHeads b) L.params (universes b.numUniverses b.large.toNat) →
      let W := opening.walkedTerm (closeArguments args argDomains terminal)
      ∀ σ τ, recursiveUnder (opening.argumentBase j)
          (recursiveSpineDomains M φ args.length (opening.argumentBase j) W) (R j) σ τ →
        IsTy (evalF M φ (openRestE W (opening.argumentBase j) args.length) σ) ∧
        IsTy (evalF M φ (openRestE W (opening.argumentBase j) args.length) τ)

/-- Each selected mutual field walk is accessible at every reached
constructor prefix. -/
theorem MutualFieldWalk.accessible {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) {j : Nat} (_bound : j < c.numFields) {field domain walked : Expr}
    (_domainAt : cl.domains[j]? = some domain) (walkedAt : cl.walked[j]? = some walked)
    (walk : MutualFieldWalk opening.annotation G b L.params opening.minimumDepth cl.recursiveFields field domain walked)
    (base : Nat) (later : L.params.length + b.members.length + j ≤ base)
    (scope : (opening.walkedTerm walked).fvarsBelow base)
    (w : Nat) (Q : Nat → Nat → Prop) (R : FrameRel V)
    (agree : R.AgreesOff (fun q => L.params.length ≤ q ∧ q < L.params.length + b.members.length))
    (levels : ∀ q arity, Q q arity → q < L.params.length + b.members.length)
    (targets : ∀ t (h : t < b.members.length), Q (L.params.length + t) b.members[t].numIndices)
    (pointFree : w ≠ 0 → PtFreeOnF Q R)
    (typed : ∀ {terminal cursor : Expr} {args argDomains : List Expr},
      MutualFieldView opening.annotation G b L.params opening.minimumDepth domain terminal args argDomains cursor →
      walked = closeArguments args argDomains terminal →
      Uniform terminal (blockHeads b) L.params (universes b.numUniverses b.large.toNat) →
      let W := opening.walkedTerm (closeArguments args argDomains terminal)
      ∀ σ τ, recursiveUnder base (recursiveSpineDomains M φ args.length base W) R σ τ →
        IsTy (evalF M φ (openRestE W base args.length) σ) ∧
        IsTy (evalF M φ (openRestE W base args.length) τ)) :
    AccOnF w Q R (walk.support M φ w base (opening.walkedTerm walked)) (evalF M φ (opening.walkedTerm walked)) ∧
      SizeOnF w R (walk.support M φ w base (opening.walkedTerm walked)) := by
  cases walk with
  | plain absent =>
    have constant := ConstOnF.of_invOnF agree (opening.absentInvariant injective absent M φ)
    exact ⟨constant.accOnF,SizeOnF.const (empty_mem_tg w)⟩
  | erased terminal cursor args domains view absent =>
    have constant := ConstOnF.of_invOnF agree (opening.absentInvariant injective
      (closeArgumentsAbsent args domains terminal view.independentDomains absent) M φ)
    exact ⟨constant.accOnF,SizeOnF.const (empty_mem_tg w)⟩
  | recursive terminal cursor args domains indices t target view memberAt shape result marked =>
    have lt : t < b.members.length := (List.getElem?_eq_some_iff.mp memberAt).1
    have arity : b.members[t] = target := (List.getElem?_eq_some_iff.mp memberAt).2
    exact opening.recursiveAccessible injective distinct opening.parameterDepthBound view result walkedAt
      base later scope M φ w Q R agree (fun q arity h => by have := levels q arity h; omega)
      (arity ▸ targets t lt) pointFree (typed view rfl (indAppUniform result))

/-- The selected support recipes and walked readings of a mutual
constructor satisfy its whole accessibility telescope. Endpoint typing
and field smallness are explicit inputs, discharged from candidate models. -/
theorem MutualOpening.walkedAccessible {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V)
    (Q : Nat → Nat → Prop)
    (levels : ∀ q arity, Q q arity → q < L.params.length + b.members.length)
    (targets : ∀ t (h : t < b.members.length), Q (L.params.length + t) b.members[t].numIndices)
    (pointFree : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      d.w φ ≠ 0 → PtFreeOnF Q (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)))
    (typed : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
      opening.EndpointsTyped M φ (fun j => underTeleF Dom (d.nP+d.k) 0 j
        (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))))
    (small : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
      ∀ j, j < c.numFields → ∀ σ τ, underTeleF Dom (d.nP+d.k) 0 j
        (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) σ τ → SmallAt (d.w φ) (Dom j σ)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
    TeleAccF (d.w φ) (opening.selectedBound M φ (d.w φ)) Q Dom (d.nP+d.k) 0 c.numFields
      (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) := by
  intro d Dom
  have parameters : d.nP = L.params.length := numParams.symm
  have members : d.k = b.members.length := mutualBlockData_k M b names normalized result isorts
  apply teleAccFOfFields
  intro j bound
  let R := underTeleF Dom (d.nP+d.k) 0 j (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))
  have agree : R.AgreesOff (fun q => L.params.length ≤ q ∧ q < L.params.length + b.members.length) := by
    rw [← parameters,← members]
    exact underTeleFAgreesOff Dom (d.nP+d.k) _ 0 j _ (liftRelAgreesOff _ _ _ _ _)
  have free : d.w φ ≠ 0 → PtFreeOnF Q R := by
    intro nz
    apply underTeleFPtFree Dom (d.nP+d.k) Q ?_ 0 j _ (pointFree nz)
    intro q arity admissible
    rw [parameters,members]
    exact levels q arity admissible
  have domainAt : cl.domains[j]? = some (cl.domains.getD j (.sort .zero)) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.domainLength])]; rfl
  have walkedAt : cl.walked[j]? = some (cl.walked.getD j (.sort .zero)) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.walkedLength])]; rfl
  have field := MutualFieldWalk.accessible opening injective distinct M φ bound domainAt walkedAt
    (opening.selectWalk j bound) (opening.argumentBase j) (Nat.le_max_left _ _)
    (ConLeche.Expr.fvarsBelow_iff.mpr (Nat.le_max_right _ _)) (d.w φ) Q R agree levels targets free
    (fun view same uniform => typed j bound domainAt view (same ▸ walkedAt) uniform)
  simp only [Nat.zero_add]
  rw [MutualOpening.selectedBound,dite_eq_left_of_eq_true (eq_true bound)]
  exact ⟨field.1,field.2,small j bound⟩

end VLean.Core.Families
