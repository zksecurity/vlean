import Proof.Families.RecursiveEndpointFrames
import Proof.Families.RecursiveTargetSpine
import Proof.Families.RecursiveIndexFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! Index readings of a walked recursive call endpoint at the frames
reached from a fitting candidate prefix by fitting argument values. -/

/-- A property of the raw valuation after every fitting sequence of
actual function arguments. -/
def OpenedEndpointHolds {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (Q : (Nat → V) → Prop) :
    (Nat → V) → List Expr → List Expr → Prop
  | σ, .fvar d _ :: args, A :: domains =>
      ∀ value, value ∈ˢ eval M φ σ ConLeche.ρ₀ (term n id A) →
        OpenedEndpointHolds n M φ Q (setF σ d value) args domains
  | σ, [], _ | σ, _, [] => Q σ
  | σ, _ :: args, _ :: domains => OpenedEndpointHolds n M φ Q σ args domains

/-- OpensWith.terminalTyped with an arbitrary property of the formed endpoint. -/
theorem OpensWith.terminalHolds {ann Γ mode t cursor terminal args domains}
    (opening : Opens ann Γ mode 0 t args domains cursor) (reduce : Reduces Γ cursor terminal)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (Q : (Nat → V) → Prop)
    (leaf : ∀ (w : World) (σ source : Nat → V), FormedAt m.M φ n w σ terminal →
      (∀ i, w.available i → σ (w.index i) = source i) → Q source)
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (source : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = source i) :
    OpenedEndpointHolds n m.M φ Q source args domains := by
  generalize hs : 0 = shared at opening
  induction opening generalizing w σ source with
  | nil =>
    exact leaf w σ source (formed.reduce m ag reduce) same
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have red : Reduces Γ t (.pi A B) := head.imp_right And.right
    have pi := formed.reduce m ag red
    have annotation := pi.domain.stripped m ag (strip rfl) cv typed
    obtain ⟨domainEq,next⟩ := pi.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
    intro value fit
    have carried : value ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) := by
      rw [← domainEq,readAtWorld w n source σ same A pi.scope.1 ConLeche.ρ₀]
      exact fit
    let source' := setF source d value
    let compact' := setF σ w.depth value
    have same' : ∀ i, (w.bind d).available i → compact' ((w.bind d).index i) = source' i := by
      intro i hi
      rcases hi with ⟨old,lt⟩ | rfl
      · simp [compact',source',World.bind,extend,Nat.ne_of_lt lt,setF,
          Nat.ne_of_lt (w.below i old),same i old]
      · simp [compact',source',World.bind,extend]
    exact ih reduce (next value carried) source' same' rfl

variable {V : Type _} [ConLeche.SetTheory V]

/-- closedEndpointTyped, keeping the reached data: every reached frame
comes with a final renumbering and raw valuation at which the opened
endpoint is the walked terminal, up to erased annotations. -/
theorem closedEndpointReach (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (closedSub : ∀ c vs h, sub c vs = some h → h.looseBVarsBounded 0 = true) (p : Nat)
    (M M' : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (ok : Nat → Prop) (idx₀ : Nat → Nat) (P : (Nat → V) → Prop) (lo : Nat) (outside : p ≤ lo)
    (frames : ∀ σ j x, P σ → lo ≤ j → P (setF σ j x))
    (Q : (Nat → V) → Prop) (terminal : Expr) (endpoint : terminal.lbr = 0) :
    ∀ (args domains : List Expr) (idx : Nat → Nat) (base : Nat) (σ source : Nat → V),
      ArgDepths ok args domains → (∀ A ∈ domains, A.lbr = 0) → lo ≤ base →
      (∀ d, idx d ≠ idx₀ d → ok d) →
      (∀ idx' σ' e, (∀ d, idx' d ≠ idx₀ d → ok d) → P σ' → e ∈ domains →
        eval M φ σ' ConLeche.ρ₀ (walkedAt n sub p idx' e) = eval M' φ σ' ConLeche.ρ₀ (term n idx' e)) →
      P σ →
      (∀ d, usesLocal d (closeArguments args domains terminal) = true → idx d < base ∧ σ (idx d) = source d) →
      OpenedEndpointHolds n M' φ Q source args domains →
      ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base
          (walkedAt n sub p idx (closeArguments args domains terminal))) σ τ →
        ∃ (idx' : Nat → Nat) (source' : Nat → V), (∀ d, idx' d ≠ idx₀ d → ok d) ∧ P τ ∧
          (∀ d, usesLocal d terminal = true → τ (idx' d) = source' d) ∧ Q source' ∧
          ConLeche.Expr.ErasedEq
            (openRestE (walkedAt n sub p idx (closeArguments args domains terminal)) base args.length)
            (walkedAt n sub p idx' terminal) := by
  intro args
  induction args with
  | nil =>
    intro domains idx base σ source shape _ _ changed _ framed agree holds τ reach
    cases domains with
    | cons => exact shape.elim
    | nil =>
      change τ = σ at reach
      subst reach
      exact ⟨idx,source,changed,framed,fun d h => (agree d h).2,holds,ConLeche.Expr.ErasedEq.rfl _⟩
  | cons x args ih =>
    intro domains idx base σ source shape inputs lower changed reading framed agree holds τ reach
    cases domains with
    | nil => cases x <;> exact shape.elim
    | cons A domains =>
      cases x <;> try exact shape.elim
      case fvar d X =>
        obtain ⟨okd,shape⟩ := shape
        have restInputs : ∀ A ∈ domains, A.lbr = 0 := fun A h => inputs A (List.mem_cons_of_mem _ h)
        have closed := closeArgumentsLoose args domains terminal restInputs endpoint
        let C := closeArguments args domains terminal
        let idx' := fun d' => if d' = d then base else idx d'
        have reopened := walkedReopen n sub closedSub p idx d base (walkedAt n sub p idx A)
          (by omega) C closed
        change SpineReach base (evalF M φ (walkedAt n sub p idx A) ::
          recursiveSpineDomains M φ args.length (base+1)
            ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A))))
          σ τ at reach
        obtain ⟨value,member,reach⟩ := reach
        rw [spineDomainsErased M φ _ _ _ _ reopened] at reach
        have usedHead : ∀ d', usesLocal d' A = true →
            usesLocal d' (closeArguments (.fvar d X :: args) (A :: domains) terminal) = true := by
          intro d' h
          change (usesLocal d' A || usesLocal d' (abstractLocal d 0 C)) = true
          simp [h]
        have carried : value ∈ˢ eval M' φ source ConLeche.ρ₀ (term n id A) := by
          have read := reading idx σ A changed framed List.mem_cons_self
          rw [termReindexValue n idx M' φ σ A,
            evalUsesLocal n id M' φ A _ source (fun d' h => (agree d' (usedHead d' h)).2)] at read
          rw [← read]
          exact member
        have changedNext : ∀ d', idx' d' ≠ idx₀ d' → ok d' := by
          intro d' different
          by_cases same : d' = d
          · subst d'; exact okd
          · apply changed d'
            simpa [idx',same] using different
        have readingNext : ∀ idx'' σ' e, (∀ d, idx'' d ≠ idx₀ d → ok d) → P σ' → e ∈ domains →
            eval M φ σ' ConLeche.ρ₀ (walkedAt n sub p idx'' e) = eval M' φ σ' ConLeche.ρ₀ (term n idx'' e) := by
          intro idx'' σ' e changed' framed' member'
          exact reading idx'' σ' e changed' framed' (List.mem_cons_of_mem _ member')
        have agreeNext : ∀ d', usesLocal d' C = true → idx' d' < base+1 ∧ setF σ base value (idx' d') = setF source d value d' := by
          intro d' used
          by_cases same : d' = d
          · subst d'
            simp [idx',setF]
          · have before : usesLocal d' (closeArguments (.fvar d X :: args) (A :: domains) terminal) = true := by
              change (usesLocal d' A || usesLocal d' (abstractLocal d 0 C)) = true
              simp [(abstractLocalUses d' d 0 C).mpr ⟨same,used⟩]
            obtain ⟨below,same'⟩ := agree d' before
            simp only [idx',same,ite_false,setF,Nat.ne_of_lt below]
            exact ⟨by omega,same'⟩
        obtain ⟨idx'',source'',changed',framed',agree',holds',erased⟩ :=
          ih domains idx' (base+1) (setF σ base value) (setF source d value) shape restInputs
          (by omega) changedNext readingNext (frames σ base value framed lower) agreeNext (holds value carried) τ reach
        refine ⟨idx'',source'',changed',framed',agree',holds',?_⟩
        change ConLeche.Expr.ErasedEq (openRestE
          ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A)))
          (base+1) args.length) _
        exact (openRestErased _ _ _ _ reopened).trans erased

/-- The raw endpoint property after a selected field view at a fitting
prefix of the full constructor telescope (OpensWith.fieldEndpoint with an
arbitrary property of the formed endpoint). -/
theorem OpensWith.fieldEndpointHolds {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D : Expr} (hit : domains[k]? = some D)
    {b member params depth terminal args argDomains cursor}
    (view : RecursiveFieldView ann Γ b member params depth D terminal args argDomains cursor)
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
  exact view.opens.terminalHolds view.reduces m ag Q leaf atField source same

theorem appsUses (d : Nat) : ∀ (xs : List Expr) (h : Expr),
    (usesLocal d h = true ∨ ∃ x ∈ xs, usesLocal d x = true) → usesLocal d (apps h xs) = true := by
  intro xs
  induction xs with
  | nil =>
    rintro h (used | ⟨x,mem,_⟩)
    · exact used
    · simp at mem
  | cons y ys ih =>
    rintro h (used | ⟨x,mem,used⟩)
    · exact ih (.app h y) (Or.inl (by simp [usesLocal,used]))
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact ih (.app h x) (Or.inl (by simp [usesLocal,used]))
      · exact ih (.app h y) (Or.inr ⟨x,tail,used⟩)

theorem appsScoped (available : Nat → Prop) : ∀ (xs : List Expr) (h : Expr),
    Scoped available (apps h xs) → Scoped available h ∧ ∀ x ∈ xs, Scoped available x := by
  intro xs
  induction xs with
  | nil => intro h sc; exact ⟨sc,by simp⟩
  | cons y ys ih =>
    intro h sc
    obtain ⟨⟨sh,sy⟩,rest⟩ := ih (.app h y) sc
    refine ⟨sh,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact sy
    · exact rest x tail

/-- A checked recursive application is the family applied to its
parameters and family-free indices. -/
theorem IndApp.recursiveTail {b member params terminal count}
    (application : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params count) :
    ∃ tail, terminal = apps (recursiveFamily b member) (params ++ tail) ∧ tail.length = count ∧
      ∀ t ∈ tail, Occurs t [recursiveFamily b member] false := by
  cases application
  rename_i allArgs slot vs lookup spine arguments length
  have hit := lookupExpr lookup
  have ceq : recursiveFamily b member = .const slot vs := by
    simpa only [List.getElem?_cons_zero,Option.some.injEq] using hit
  have same : slot = member.former.index := (Expr.const.inj ceq).1.symm
  subst slot
  obtain ⟨tail,argsAt,absent⟩ := IndArgs.extendsParams arguments
  refine ⟨tail,?_,?_,absent⟩
  · simpa only [argsAt,apps,recursiveFamily] using LiftProof.spineForm spine
  · rw [argsAt,List.length_append] at length; omega

/-- With canonical parameters, the walked recursive application is the
member hole applied to the walked indices. -/
theorem walkedRecursiveApplication {b member params tail} (names : Names) (idx : Nat → Nat)
    (parameters : params.map (fun p => (term (declarationNames names b.recFormals) idx p).eraseFVarTys) =
      ConLeche.nestPhs params.length) :
    let sub := ConLeche.nestCanonSub [names.constant member.former.index]
      ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
    walkedAt (declarationNames names b.recFormals) sub params.length idx
        (apps (recursiveFamily b member) (params ++ tail)) =
      ConLeche.Expr.mkAppN (.fvar params.length (.sort .zero))
        (tail.map (walkedAt (declarationNames names b.recFormals) sub params.length idx)) := by
  intro sub
  let ns := declarationNames names b.recFormals
  let tr := fun e => (term ns idx e).eraseFVarTys
  let levels := (familyFormals b.numUniverses).map ConLeche.Level.param
  have replaced : sub (names.constant member.former.index) levels =
      some (.fvar params.length (.sort .zero)) := by simp [sub,levels,ConLeche.nestCanonSub]
  have placeholders : (ConLeche.Expr.mkAppN (.const (names.constant member.former.index) levels)
      (ConLeche.nestPhs params.length)).phApp? 0 params.length =
      some (names.constant member.former.index,levels) := by
    apply phApp?_mkAppN_params _ _ (nestPhs_length _)
    intro i x atIndex
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [nestPhs_length] at bound
    exact ⟨_,by simpa using Option.some.inj (atIndex.symm.trans (nestPhs_getElem? bound))⟩
  unfold walkedAt apps
  rw [RecursorProof.translateApps,eraseApplication,List.map_map,List.map_append]
  change (ConLeche.Expr.mkAppN (.const (names.constant member.former.index)
    ((universes b.numUniverses b.large.toNat).map (level ns)))
    (params.map tr ++ tail.map tr)).replaceApps sub 0 params.length = _
  rw [selectedFormals b names,parameters,ConLeche.Expr.replaceApps_mkAppN_hit replaced placeholders,List.map_map]
  rfl

/-- Erasure-equal terms read their argument spines identically. -/
theorem erasedArgsValues (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (τ : Nat → V)
    (e : ConLeche.Expr) (hole : Nat) (ty : ConLeche.Expr) (xs : List ConLeche.Expr)
    (erased : ConLeche.Expr.ErasedEq e (ConLeche.Expr.mkAppN (.fvar hole ty) xs)) :
    e.getAppArgs.map (fun a => evalF M φ a τ) = xs.map (fun a => eval M φ τ ConLeche.ρ₀ a) := by
  obtain ⟨_,lengths,each⟩ := ConLeche.Model.erasedEq_getApp _ _ erased
  have spine : (ConLeche.Expr.mkAppN (.fvar hole ty) xs).getAppArgs = xs := by
    rw [ConLeche.Expr.getAppArgs_mkAppN]; rfl
  rw [spine] at lengths each
  apply List.ext_getElem (by simp [lengths])
  intro j left right
  simp only [List.getElem_map]
  exact eval_erasedEq τ (each j _ _ (List.getElem?_eq_getElem (by simpa using left))
    (List.getElem?_eq_getElem (by simpa using right))) ConLeche.ρ₀

/-- The indices of a recursive call endpoint, read from the opened
walked spine, fit the candidate member at every frame reached from a
fitting candidate prefix by fitting walked argument values. -/
theorem RecursiveOpening.walkedIndexFit {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 names env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    {i : Nat} {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : opening.fieldDomains[i]? = some domain)
    (view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      domain terminal args argDomains cursor)
    (application : IndApp terminal [recursiveFamily b member] 0
      (universes b.numUniverses b.large.toNat) params member.numIndices)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (sized : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ prior))
    (base : Nat) (later : params.length+1+i ≤ base) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base W)
        (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) τ →
      FitsS (d.ids 0 φ ps) ((openRestE W base args.length).getAppArgs.map (fun index => evalF M φ index τ)) := by
  intro d W τ reach
  let ns := declarationNames names b.recFormals
  let idx₀ := recursiveDepth params.length 1 opening.depths
  let sub := ConLeche.nestCanonSub [names.constant member.former.index]
    ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
  have size : ps.length = params.length := count.trans numParams.symm
  have parameters : d.nP = params.length := numParams.symm
  have members : d.k = 1 := rfl
  have atAll : (opening.paramDomains ++ opening.fieldDomains)[params.length+i]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  obtain ⟨tail,form,countTail,absent⟩ := IndApp.recursiveTail application
  let Q : (Nat → V) → Prop := fun s =>
    params.map (fun x => eval m.M φ s ConLeche.ρ₀ (term ns id x)) = ps →
      FitsS (d.ids 0 φ ps) (tail.map (fun x => eval m.M φ s ConLeche.ρ₀ (term ns id x)))
  have leaf : ∀ (w : World) (σ source : Nat → V), FormedAt m.M φ ns w σ terminal →
      (∀ i, w.available i → σ (w.index i) = source i) → Q source := by
    intro w σ source fm same paramsAt
    have typed := fm.type
    have inScope := fm.scope
    rw [form] at typed inScope
    rw [apps,RecursorProof.translateApps,List.map_append] at typed
    have each := (appsScoped w.available _ _ inScope).2
    have readOne : ∀ x ∈ params ++ tail, eval m.M φ σ ConLeche.ρ₀ (term ns w.index x) =
        eval m.M φ source ConLeche.ρ₀ (term ns id x) :=
      fun x mem => readAtWorld w ns source σ same x (each x mem) ConLeche.ρ₀
    have fits := candidateEndpointFits d 0 φ ps X sized (by change 0 < 1; omega) m.M σ ConLeche.ρ₀
      (term ns w.index (recursiveFamily b member)) (params.map (term ns w.index)) (tail.map (term ns w.index))
      (by
        rw [List.map_map,← paramsAt]
        exact List.map_congr_left (fun x mem => readOne x (List.mem_append_left _ mem)))
      (by
        simp only [recursiveFamily,term,eval_const]
        rw [selectedFormals b names,List.map_map]
        exact read)
      (by rw [List.length_map,countTail]; rfl) typed
    rw [List.map_map] at fits
    change FitsS _ (tail.map (fun x => eval m.M φ σ ConLeche.ρ₀ (term ns w.index x))) at fits
    rwa [List.map_congr_left (fun x mem => readOne x (List.mem_append_right _ mem))] at fits
  have holds := opening.rawTelescope.fieldEndpointHolds m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view (ps ++ prior) fit Q leaf
  obtain ⟨_,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpoint m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view (ps ++ prior) fit
  let P : (Nat → V) → Prop := fun σ => ∃ prior', σ = blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior'
  have frames : ∀ σ j x, P σ → params.length+1 ≤ j → P (setF σ j x) := by
    rintro σ j x ⟨prior',rfl⟩ beyond
    exact blockFrameSet d.nP d.k ps _ prior' j x (by rw [parameters,members]; exact beyond)
  have shape := view.opens.argDepths (fun q => opening.minimumDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  obtain ⟨idx',source',changed,⟨prior',rfl⟩,agreeT,holdsT,erased⟩ :=
    closedEndpointReach ns sub (nestCanonSubClosed _ _ _) params.length M m.M φ
    (fun q => opening.minimumDepth ≤ q) idx₀ P (params.length+1) (Nat.le_succ _) frames Q terminal endpoint
    args argDomains idx₀ base (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior)
    (fun q => (ps ++ prior).getD (opening.depths q) empty) shape inputs (by omega) (fun q h => (h rfl).elim)
    (by
      intro idx' σ' e moved framed inside
      obtain ⟨prior',rfl⟩ := framed
      exact opening.candidateReadingAt injective numParams
        (.uniform_plain _ _ _ _ (view.independentDomains e inside)) idx' moved M m.M normal result isorts
        agree literals φ ps prior' X count read)
    ⟨prior,rfl⟩
    (by
      intro q used
      have early := below q used
      refine ⟨?_,?_⟩
      · simp only [idx₀,recursiveDepth]
        split <;> omega
      · change blockFrame d.nP d.k ps _ prior (recursiveDepth params.length 1 opening.depths q) = _
        rw [parameters,members]
        exact recursiveFramePullback params.length 1 ps _ prior size opening.depths q)
    holds τ reach
  -- Parameters use only locals below the argument depths.
  have paramLocal : ∀ q, ∀ x ∈ params, usesLocal q x = true → idx' q = idx₀ q := by
    intro q x mem used
    apply Classical.byContradiction
    intro different
    have far := changed q different
    have near := Nat.lt_of_lt_of_le (usesLocalBelow q x used)
      (Nat.le_trans (memberFvbBound mem) opening.parameterDepthBound)
    change opening.minimumDepth ≤ q at far
    omega
  have canonical : params.map (fun x => (term ns idx' x).eraseFVarTys) = ConLeche.nestPhs params.length := by
    rw [← FieldOpeningAt.parametersCanonical opening.frame]
    apply List.map_congr_left
    intro x member
    apply termErasedCongr
    intro q used
    exact paramLocal q x member used
  have usedTerminal : ∀ q, ∀ x ∈ params ++ tail, usesLocal q x = true → usesLocal q terminal = true := by
    intro q x mem used
    rw [form]
    exact appsUses q _ _ (Or.inr ⟨x,mem,used⟩)
  have readRaw : ∀ x ∈ params ++ tail, eval m.M φ source' ConLeche.ρ₀ (term ns id x) =
      eval m.M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀ (term ns idx' x) := by
    intro x mem
    rw [termReindexValue ns idx' m.M φ _ x]
    exact evalUsesLocal ns id m.M φ x _ _ (fun q used => (agreeT q (usedTerminal q x mem used)).symm) ConLeche.ρ₀
  have paramsAt : params.map (fun x => eval m.M φ source' ConLeche.ρ₀ (term ns id x)) = ps := by
    apply List.ext_getElem (by simp [size])
    intro j inMap inPs
    have inParams : j < params.length := by simpa using inMap
    obtain ⟨q,A,eq,dq⟩ := FieldOpeningAt.position opening.frame
      (show (params ++ opening.fields)[j]? = some params[j] by
        rw [List.getElem?_append_left inParams]; simp)
    simp only [List.getElem_map]
    rw [readRaw _ (List.mem_append_left _ (List.getElem_mem inParams))]
    have usedParam : usesLocal q params[j] = true := by rw [eq]; simp [usesLocal]
    rw [eq]
    simp only [term,eval_fvar]
    rw [paramLocal q _ (List.getElem_mem inParams) usedParam]
    change blockFrame d.nP d.k ps _ prior' (recursiveDepth params.length 1 opening.depths q) = _
    rw [parameters,members,recursiveFramePullback params.length 1 ps _ prior' size opening.depths q,dq,
      List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    rfl
  have values := erasedArgsValues M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') _ params.length (.sort .zero) _
    (erased.trans (by rw [form,walkedRecursiveApplication names idx' canonical]; exact ConLeche.Expr.ErasedEq.rfl _))
  change FitsS (d.ids 0 φ ps) ((openRestE W base args.length).getAppArgs.map (fun a => evalF M φ a _))
  rw [show W = walkedAt ns sub params.length idx₀ (closeArguments args argDomains terminal) from rfl,values,
    List.map_map]
  have readIndex : ∀ x ∈ tail, eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀
      (walkedAt ns sub params.length idx' x) = eval m.M φ source' ConLeche.ρ₀ (term ns id x) := by
    intro x mem
    rw [readRaw x (List.mem_append_right _ mem)]
    exact opening.candidateReadingAt injective numParams (.uniform_plain _ _ _ _ (absent x mem)) idx'
      changed M m.M normal result isorts agree literals φ ps prior' X count read
  change FitsS _ (tail.map (fun x => eval M φ (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior') ConLeche.ρ₀
    (walkedAt ns sub params.length idx' x)))
  rw [List.map_congr_left readIndex]
  exact holdsT paramsAt

end VLean.Core.Families
