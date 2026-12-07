import Proof.Families.MutualCallIndexFit
import Proof.Families.RecursiveWalkedIndexFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- `OpensWith.fieldEndpointHolds` for any field view: it uses only the view's
argument opening and endpoint reduction. -/
theorem OpensWith.fieldEndpointHoldsOf {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D : Expr} (hit : domains[k]? = some D)
    {terminal cursor : Expr} {args argDomains : List Expr}
    (opens : Opens ann Γ false 0 D args argDomains cursor) (reduces : Reduces Γ cursor terminal)
    (values : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ k ConLeche.ρ₀ (term n emptyWorld.index t)) values)
    (Q : (Nat → V) → Prop)
    (leaf : ∀ (w : World) (σ source : Nat → V), FormedAt m.M φ n w σ terminal →
      (∀ i, w.available i → σ (w.index i) = source i) → Q source) :
    OpenedEndpointHolds n m.M φ Q (fun d => values.getD (idx d) empty) args argDomains := by
  let source := fun d => values.getD (idx d) empty
  let current := openedWorld emptyWorld (vars.take k)
  have atField := opening.fieldFormed m ag formed shared k D hit values fit
  have lengths : domains.length = vars.length := OpensWith.domainLength opening
  have valid : k < vars.length := lengths ▸ (List.getElem?_eq_some_iff.mp hit).1
  have selectedCount : (vars.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt valid)]
  have same : ∀ d, current.available d → openedValues ConLeche.σ₀ 0 values (current.index d) = source d := by
    apply openedValuesSame (vars.take k) values emptyWorld ConLeche.σ₀ source
      (fit.length_eq.trans selectedCount.symm)
    · intro i x v hx hv
      have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp hx).1
      have atRaw : vars[i]? = some x := by simpa [List.getElem?_take,before] using hx
      obtain ⟨d,A,rfl,position⟩ := positions i x atRaw
      refine ⟨d,A,rfl,?_⟩
      simp only [source,position,List.getD_eq_getElem?_getD,hv,Option.getD_some]
    · intro i impossible
      exact impossible.elim
  exact opens.terminalHolds reduces m ag Q leaf atField source same

/-- A checked application of any member is that member's family applied
to the parameters and family-free indices. -/
theorem IndApp.memberTail {b : Block} {t : Nat} {tm : Member} {params : List Expr} {terminal : Expr} {count : Nat}
    (targetAt : b.members[t]? = some tm)
    (application : IndApp terminal (blockHeads b) t
      (universes b.numUniverses b.large.toNat) params count) :
    ∃ tail, terminal = apps (recursiveFamily b tm) (params ++ tail) ∧ tail.length = count ∧
      ∀ x ∈ tail, Occurs x (blockHeads b) false := by
  cases application
  rename_i allArgs slot vs lookup spine arguments length
  have hit := lookupExpr lookup
  have atHeads : (blockHeads b)[t]? = some (recursiveFamily b tm) := by
    simp [blockHeads,targetAt]
  have ceq : recursiveFamily b tm = .const slot vs := Option.some.inj (atHeads.symm.trans hit)
  have same : slot = tm.former.index := (Expr.const.inj ceq).1.symm
  subst slot
  obtain ⟨tail,argsAt,absent⟩ := IndArgs.extendsParams arguments
  refine ⟨tail,?_,?_,absent⟩
  · simpa only [argsAt,apps,recursiveFamily] using LiftProof.spineForm spine
  · rw [argsAt,List.length_append] at length; omega

/-- With canonical parameters, the walked application of any member is
some member hole applied to the walked indices. -/
theorem walkedMemberApplication {b : Block} {t : Nat} {tm : Member} {params tail : List Expr}
    (names : Names) (idx : Nat → Nat) (targetAt : b.members[t]? = some tm)
    (parameters : params.map (fun p => (term (declarationNames names b.recFormals) idx p).eraseFVarTys) =
      ConLeche.nestPhs params.length) :
    let sub := ConLeche.nestCanonSub (blockFormerNames b names)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
    ∃ hole, walkedAt (declarationNames names b.recFormals) sub params.length idx
        (apps (recursiveFamily b tm) (params ++ tail)) =
      ConLeche.Expr.mkAppN (.fvar hole (.sort .zero))
        (tail.map (walkedAt (declarationNames names b.recFormals) sub params.length idx)) := by
  intro sub
  let ns := declarationNames names b.recFormals
  let tr := fun e => (term ns idx e).eraseFVarTys
  let levels := (familyFormals b.numUniverses).map ConLeche.Level.param
  let nm := names.constant tm.former.index
  have mem : nm ∈ blockFormerNames b names :=
    List.mem_map.mpr ⟨tm,List.mem_of_getElem? targetAt,rfl⟩
  obtain ⟨j,atJ⟩ : ∃ j, (blockFormerNames b names).findIdx? (fun x => x == nm) = some j := by
    cases eq : (blockFormerNames b names).findIdx? (fun x => x == nm) with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have no := List.findIdx?_eq_none_iff.mp eq nm mem
      simp at no
  have replaced : sub nm levels = some (.fvar (params.length+j) (.sort .zero)) := by
    simp [sub,levels,ConLeche.nestCanonSub,atJ]
  have placeholders : (ConLeche.Expr.mkAppN (.const nm levels)
      (ConLeche.nestPhs params.length)).phApp? 0 params.length = some (nm,levels) := by
    apply phApp?_mkAppN_params _ _ (nestPhs_length _)
    intro i x atIndex
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [nestPhs_length] at bound
    exact ⟨_,by simpa using Option.some.inj (atIndex.symm.trans (nestPhs_getElem? bound))⟩
  refine ⟨params.length+j,?_⟩
  unfold walkedAt apps
  rw [RecursorProof.translateApps,eraseApplication,List.map_map,List.map_append]
  change (ConLeche.Expr.mkAppN (.const nm
    ((universes b.numUniverses b.large.toNat).map (level ns)))
    (params.map tr ++ tail.map tr)).replaceApps sub 0 params.length = _
  rw [selectedFormals b names,parameters,ConLeche.Expr.replaceApps_mkAppN_hit replaced placeholders,List.map_map]
  rfl

/-- The indices of a recursive call endpoint, read from the opened
walked spine, fit the candidate member at every frame reached from a
fitting candidate prefix by fitting walked argument values. -/
theorem MutualOpening.walkedIndexFit {b L i member c cl Γ names}
    (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    {position : Nat} {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : cl.domains[position]? = some domain)
    (view : MutualFieldView opening.annotation Γ b L.params (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
      domain terminal args argDomains cursor)
    {t : Nat} {tm : Member} (targetAt : b.members[t]? = some tm)
    (application : IndApp terminal (blockHeads b) t
      (universes b.numUniverses b.large.toNat) L.params tm.numIndices)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b names).contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k)
    (sized : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior))
    (base : Nat) (later : L.params.length+b.members.length+position ≤ base) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base W)
        (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) τ →
      FitsS (d.ids t φ ps) ((openRestE W base args.length).getAppArgs.map (fun index => evalF M φ index τ)) := by
  intro d W τ reach
  let ns := declarationNames names b.recFormals
  let K := b.members.length
  let minDepth := max (arrayFvb cl.fields) (arrayFvb L.prefixVars)
  let idx₀ := recursiveDepth L.params.length K opening.depths
  let sub := ConLeche.nestCanonSub (blockFormerNames b names)
    ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length
  have tlt : t < b.members.length := (List.getElem?_eq_some_iff.mp targetAt).1
  have tmAt : b.members[t] = tm := (List.getElem?_eq_some_iff.mp targetAt).2
  have size : ps.length = L.params.length := count.trans numParams.symm
  have parameters : d.nP = L.params.length := numParams.symm
  have members : d.k = K := mutualBlockData_k M b names normalized result isorts
  have readT : appList (m.M (names.constant tm.former.index) ((familyFormals b.numUniverses).map φ)) ps =
      d.toLfp.holeVal φ ps X t := by
    have r := read t tlt
    simp only [tmAt] at r
    exact r
  have atAll : (cl.paramDomains ++ cl.domains)[L.params.length+position]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  obtain ⟨tail,form,countTail,absent⟩ := IndApp.memberTail targetAt application
  let Q : (Nat → V) → Prop := fun s =>
    L.params.map (fun x => eval m.M φ s ConLeche.ρ₀ (term ns id x)) = ps →
      FitsS (d.ids t φ ps) (tail.map (fun x => eval m.M φ s ConLeche.ρ₀ (term ns id x)))
  have leaf : ∀ (w : World) (σ source : Nat → V), FormedAt m.M φ ns w σ terminal →
      (∀ i, w.available i → σ (w.index i) = source i) → Q source := by
    intro w σ source fm same paramsAt
    have typed := fm.type
    have inScope := fm.scope
    rw [form] at typed inScope
    rw [apps,RecursorProof.translateApps,List.map_append] at typed
    have each := (appsScoped w.available _ _ inScope).2
    have readOne : ∀ x ∈ L.params ++ tail, eval m.M φ σ ConLeche.ρ₀ (term ns w.index x) =
        eval m.M φ source ConLeche.ρ₀ (term ns id x) :=
      fun x mem => readAtWorld w ns source σ same x (each x mem) ConLeche.ρ₀
    have fits := candidateEndpointFits d t φ ps X sized (by change t < d.k; rw [members]; exact tlt) m.M σ ConLeche.ρ₀
      (term ns w.index (recursiveFamily b tm)) (L.params.map (term ns w.index)) (tail.map (term ns w.index))
      (by
        rw [List.map_map,← paramsAt]
        exact List.map_congr_left (fun x mem => readOne x (List.mem_append_left _ mem)))
      (by
        simp only [recursiveFamily,term,eval_const]
        rw [selectedFormals b names,List.map_map]
        exact readT)
      (by rw [List.length_map,countTail,mutualBlockData_nIdx M b names normalized result isorts targetAt]) typed
    rw [List.map_map] at fits
    change FitsS _ (tail.map (fun x => eval m.M φ σ ConLeche.ρ₀ (term ns w.index x))) at fits
    rwa [List.map_congr_left (fun x mem => readOne x (List.mem_append_right _ mem))] at fits
  have holds := opening.rawTelescope.fieldEndpointHoldsOf m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view.opens view.reduces (ps ++ prior) fit Q leaf
  obtain ⟨_,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpointOf m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view.opens view.reduces (ps ++ prior) fit
  let P : (Nat → V) → Prop := fun σ => ∃ prior', σ = blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior'
  have frames : ∀ σ j x, P σ → L.params.length+K ≤ j → P (setF σ j x) := by
    rintro σ j x ⟨prior',rfl⟩ beyond
    exact blockFrameSet d.nP d.k ps _ prior' j x (by rw [parameters,members]; exact beyond)
  have shape := view.opens.argDepths (fun q => minDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  obtain ⟨idx',source',changed,⟨prior',rfl⟩,agreeT,holdsT,erased⟩ :=
    closedEndpointReach ns sub (nestCanonSubClosed _ _ _) L.params.length M m.M φ
    (fun q => minDepth ≤ q) idx₀ P (L.params.length+K) (Nat.le_add_right _ _) frames Q terminal endpoint
    args argDomains idx₀ base (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior)
    (fun q => (ps ++ prior).getD (opening.depths q) empty) shape inputs (by omega) (fun q h => (h rfl).elim)
    (by
      intro idx' σ' e moved framed inside
      obtain ⟨prior',rfl⟩ := framed
      exact opening.candidateReadingAt injective numParams
        (.uniform_plain _ _ _ _ (view.independentDomains e inside)) idx' moved M m.M normalized result isorts
        agree literals φ ps prior' X count read)
    ⟨prior,rfl⟩
    (by
      intro q used
      have early := below q used
      refine ⟨?_,?_⟩
      · simp only [idx₀,recursiveDepth]
        split <;> omega
      · change blockFrame d.nP d.k ps _ prior (recursiveDepth L.params.length K opening.depths q) = _
        rw [parameters,members]
        exact recursiveFramePullback L.params.length K ps _ prior size opening.depths q)
    holds τ reach
  -- Parameters use only locals below the argument depths.
  have paramLocal : ∀ q, ∀ x ∈ L.params, usesLocal q x = true → idx' q = idx₀ q := by
    intro q x mem used
    apply Classical.byContradiction
    intro different
    have far := changed q different
    have near := Nat.lt_of_lt_of_le (usesLocalBelow q x used)
      (Nat.le_trans (memberFvbBound mem) opening.parameterDepthBound)
    change minDepth ≤ q at far
    omega
  have canonical : L.params.map (fun x => (term ns idx' x).eraseFVarTys) = ConLeche.nestPhs L.params.length := by
    rw [← FieldOpeningAt.parametersCanonicalK opening.frame K]
    apply List.map_congr_left
    intro x member
    apply termErasedCongr
    intro q used
    exact paramLocal q x member used
  have usedTerminal : ∀ q, ∀ x ∈ L.params ++ tail, usesLocal q x = true → usesLocal q terminal = true := by
    intro q x mem used
    rw [form]
    exact appsUses q _ _ (Or.inr ⟨x,mem,used⟩)
  have readRaw : ∀ x ∈ L.params ++ tail, eval m.M φ source' ConLeche.ρ₀ (term ns id x) =
      eval m.M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀ (term ns idx' x) := by
    intro x mem
    rw [termReindexValue ns idx' m.M φ _ x]
    exact evalUsesLocal ns id m.M φ x _ _ (fun q used => (agreeT q (usedTerminal q x mem used)).symm) ConLeche.ρ₀
  have paramsAt : L.params.map (fun x => eval m.M φ source' ConLeche.ρ₀ (term ns id x)) = ps := by
    apply List.ext_getElem (by simp [size])
    intro j inMap inPs
    have inParams : j < L.params.length := by simpa using inMap
    obtain ⟨q,A,eq,dq⟩ := FieldOpeningAt.position opening.frame
      (show (L.params ++ cl.fields)[j]? = some L.params[j] by
        rw [List.getElem?_append_left inParams]; simp)
    simp only [List.getElem_map]
    rw [readRaw _ (List.mem_append_left _ (List.getElem_mem inParams))]
    have usedParam : usesLocal q L.params[j] = true := by rw [eq]; simp [usesLocal]
    rw [eq]
    simp only [term,eval_fvar]
    rw [paramLocal q _ (List.getElem_mem inParams) usedParam]
    change blockFrame d.nP d.k ps _ prior' (recursiveDepth L.params.length K opening.depths q) = _
    rw [parameters,members,recursiveFramePullback L.params.length K ps _ prior' size opening.depths q,dq,
      List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  obtain ⟨hole,application'⟩ := walkedMemberApplication (b := b) (tail := tail) names idx' targetAt canonical
  have values := erasedArgsValues M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') _ hole (.sort .zero) _
    (erased.trans (by rw [form,application']; exact ConLeche.Expr.ErasedEq.rfl _))
  change FitsS (d.ids t φ ps) ((openRestE W base args.length).getAppArgs.map (fun a => evalF M φ a _))
  rw [show W = walkedAt ns sub L.params.length idx₀ (closeArguments args argDomains terminal) from rfl,values,
    List.map_map]
  have readIndex : ∀ x ∈ tail, eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀
      (walkedAt ns sub L.params.length idx' x) = eval m.M φ source' ConLeche.ρ₀ (term ns id x) := by
    intro x mem
    rw [readRaw x (List.mem_append_right _ mem)]
    exact opening.candidateReadingAt injective numParams (.uniform_plain _ _ _ _ (absent x mem)) idx'
      changed M m.M normalized result isorts agree literals φ ps prior' X count read
  change FitsS _ (tail.map (fun x => eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀
    (walkedAt ns sub L.params.length idx' x)))
  rw [List.map_congr_left readIndex]
  exact holdsT paramsAt

end VLean.Core.Families
