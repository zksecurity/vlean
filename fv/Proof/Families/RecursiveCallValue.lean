import Proof.Families.RecursiveHypothesisRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! The actual recursive call of a recursive row, read at a raw valuation
of the constructor's parameters and fields, is the lambda over the row's
generated argument telescope of the applied recursor at the generated
indices and the field applied to the arguments. The lambda readings
mirror the Pi readings of `RecursiveHypothesisValue`. -/

variable {V : Type _} [ConLeche.SetTheory V]

/-- `openedPiValue` with lambdas: supply values at opened local depths
under abstractions over the actual domains. -/
noncomputable def openedLambdaValue
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
    (Nat → V) → List Expr → List Expr → Expr → V
  | σ, .fvar d _ :: args, A :: domains, terminal =>
      ConLeche.SetModel.lamV (eval M φ σ ρ (term n idx A)) fun x =>
        openedLambdaValue n idx M φ ρ (setF σ (idx d) x) args domains terminal
  | σ, [], _, terminal | σ, _, [], terminal => eval M φ σ ρ (term n idx terminal)
  | σ, _ :: args, _ :: domains, terminal => openedLambdaValue n idx M φ ρ σ args domains terminal


private theorem lamTermBelow (ns : Names) {k : Nat} : ∀ e : Expr, e.fvb ≤ k → (term ns id e).fvarsBelow k := by
  intro e
  induction e <;> intro h <;> simp_all [term,Expr.fvb,ConLeche.Expr.fvarsBelow,Nat.max_le] <;> omega

private theorem lamAbsFvb {e out : Expr} {d k : Nat} {a : Expr} (h : Abs e [.fvar d a] d k out)
    (bound : out.fvb ≤ d) : e.fvb ≤ d+1 := by
  generalize hs : [Expr.fvar d a] = xs at h
  induction h with
  | abs_skip _ _ _ _ _ b => omega
  | abs_hit i j t xs d k _ lookup =>
    rw [← hs] at lookup
    have eq := lookupExpr lookup
    cases j with
    | zero => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [Expr.fvb]
    | succ j => simp at eq
  | abs_keep => exact Nat.le_succ_of_le bound
  | _ => simp_all [Expr.fvb,Nat.max_le] <;> omega

private theorem lamAbsRead (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {e out ty : Expr} {d : Nat} (h : Abs e [.fvar d ty] d 0 out) (bound : out.fvb ≤ d) (closed : e.lbr = 0)
    (τ : Nat → V) (x : V) :
    eval M φ τ (ConLeche.push x ConLeche.ρ₀) (term ns id out) = eval M φ (setF τ d x) ConLeche.ρ₀ (term ns id e) := by
  rw [singletonAbstraction ns d 0 e ty out h bound,← instE_zero]
  apply eval_abstract1F
  · rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm,closed]; exact Nat.le_refl _
  · exact lamTermBelow ns e (lamAbsFvb h bound)

/-- Appending one binder to an opened reading is reading its one-binder
lambda as the endpoint of the shorter reading. -/
theorem openedLambdaValueSnoc (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (x A e t : Expr)
    (last : ∀ σ', eval M φ σ' ConLeche.ρ₀ (term n id t) = openedLambdaValue n id M φ ConLeche.ρ₀ σ' [x] [A] e) :
    ∀ (p doms : List Expr) (σ : Nat → V), p.length = doms.length →
      openedLambdaValue n id M φ ConLeche.ρ₀ σ (p ++ [x]) (doms ++ [A]) e =
        openedLambdaValue n id M φ ConLeche.ρ₀ σ p doms t := by
  intro p
  induction p with
  | nil =>
    intro doms σ len
    cases doms with
    | nil => exact (last σ).symm
    | cons => simp at len
  | cons y p ih =>
    intro doms σ len
    cases doms with
    | nil => simp at len
    | cons B doms =>
      have len' : p.length = doms.length := by simpa using len
      cases y <;> try exact ih doms σ len'
      case fvar d Y =>
        change ConLeche.SetModel.lamV _ _ = ConLeche.SetModel.lamV _ _
        congr 1
        funext v
        exact ih doms _ len'

/-- (a) A lambda closed over opened locals reads as the opened reading over
their carried annotations. -/
theorem closeLamValue (ns : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    {body : Expr} {xs : List Expr} {out : Expr} (lam : CloseLam Abs body xs out) (σ : Nat → V) :
    eval M φ σ ConLeche.ρ₀ (term ns id out) =
      openedLambdaValue ns id M φ ConLeche.ρ₀ σ xs (xs.map localDomain) body := by
  induction lam generalizing σ with
  | close_lam_nil e _ => rfl
  | close_lam_snoc e ty b out d p bound abs prev src _ ih =>
    rw [ih σ,List.map_append]
    have single : [Expr.fvar d ty].map localDomain = [ty] := rfl
    rw [single,openedLambdaValueSnoc ns M φ (.fvar d ty) ty e (.lam ty b) ?_ p (p.map localDomain) σ (by simp)]
    intro σ'
    simp only [term,eval_lam]
    change _ = ConLeche.SetModel.lamV _ fun v => eval M φ (setF σ' d v) ConLeche.ρ₀ (term ns id e)
    congr 1
    funext v
    exact lamAbsRead ns abs bound src σ' v

/-- (b) At a formed cursor, the opened reading over the carried
annotations equals the reading over the actual domains, for any
endpoint. -/
theorem OpensWith.annotatedLambdaValue {ann Γ mode t cursor args domains}
    (opening : Opens ann Γ mode 0 t args domains cursor)
    {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (source : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = source i) (body : Expr) :
    openedLambdaValue n id m.M φ ConLeche.ρ₀ source args (args.map localDomain) body =
      openedLambdaValue n id m.M φ ConLeche.ρ₀ source args domains body := by
  generalize hs : 0 = shared at opening
  induction opening generalizing w σ source with
  | nil => rfl
  | @pi t A X B inner z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have red : Reduces Γ t (.pi A B) := head.imp_right And.right
    have pi := formed.reduce m ag red
    have annotation := pi.domain.stripped m ag (strip rfl) cv typed
    obtain ⟨domainEq,next⟩ := pi.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
    have rawEq : eval m.M φ source ConLeche.ρ₀ (term n id X) = eval m.M φ source ConLeche.ρ₀ (term n id A) := by
      rw [← readAtWorld w n source σ same A pi.scope.1 ConLeche.ρ₀,
        ← readAtWorld w n source σ same X annotation.scope ConLeche.ρ₀,domainEq]
    change ConLeche.SetModel.lamV (eval m.M φ source ConLeche.ρ₀ (term n id X)) _ =
      ConLeche.SetModel.lamV (eval m.M φ source ConLeche.ρ₀ (term n id A)) _
    rw [rawEq]
    apply lamV_congr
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
    exact ih (next value carried) source' same' rfl

/-- (c) closedEndpointReach as a value equation: the opened reading of an
arbitrary endpoint over the actual argument domains is the lambda over the
walked argument telescope, given the endpoint's value at every reached
raw valuation. -/
theorem closedEndpointLambda (n : Names) (sub : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr)
    (closedSub : ∀ c vs h, sub c vs = some h → h.looseBVarsBounded 0 = true) (p : Nat)
    (M M' : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (ok : Nat → Prop) (idx₀ : Nat → Nat) (P : (Nat → V) → Prop) (lo : Nat) (outside : p ≤ lo)
    (frames : ∀ σ j x, P σ → lo ≤ j → P (setF σ j x))
    (Q : (Nat → V) → Prop) (terminal : Expr) (endpoint : terminal.lbr = 0) (body : Expr) :
    ∀ (args domains : List Expr) (idx : Nat → Nat) (base : Nat) (σ source : Nat → V) (G : List V → V),
      ArgDepths ok args domains → (∀ A ∈ domains, A.lbr = 0) → lo ≤ base →
      (∀ d, idx d ≠ idx₀ d → ok d) →
      (∀ idx' σ' e, (∀ d, idx' d ≠ idx₀ d → ok d) → P σ' → e ∈ domains →
        eval M φ σ' ConLeche.ρ₀ (walkedAt n sub p idx' e) = eval M' φ σ' ConLeche.ρ₀ (term n idx' e)) →
      P σ →
      (∀ d, usesLocal d (closeArguments args domains terminal) = true → idx d < base ∧ σ (idx d) = source d) →
      OpenedEndpointHolds n M' φ Q source args domains →
      (args.map localDepth).Nodup →
      (∀ (values : List V) (idx' : Nat → Nat) (source' : Nat → V),
        FitsS (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base
          (walkedAt n sub p idx (closeArguments args domains terminal))) σ) values →
        (∀ d, idx' d ≠ idx₀ d → ok d) →
        P (ConLeche.Model.Rules.setFList σ base values) →
        (∀ d, usesLocal d terminal = true → ConLeche.Model.Rules.setFList σ base values (idx' d) = source' d) →
        Q source' →
        argumentValues source' args = values →
        (∀ d, d ∉ args.map localDepth → source' d = source d) →
        ConLeche.Expr.ErasedEq
          (openRestE (walkedAt n sub p idx (closeArguments args domains terminal)) base args.length)
          (walkedAt n sub p idx' terminal) →
        eval M' φ source' ConLeche.ρ₀ (term n id body) = G values) →
      openedLambdaValue n id M' φ ConLeche.ρ₀ source args domains body =
        lamTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base
          (walkedAt n sub p idx (closeArguments args domains terminal))) σ) G := by
  intro args
  induction args with
  | nil =>
    intro domains idx base σ source G shape _ _ changed _ framed agree holds _ leaf
    cases domains with
    | cons => exact shape.elim
    | nil =>
      exact leaf [] idx source trivial changed framed (fun d h => (agree d h).2) holds rfl
        (fun _ _ => rfl) (ConLeche.Expr.ErasedEq.rfl _)
  | cons x args ih =>
    intro domains idx base σ source G shape inputs lower changed reading framed agree holds nodup leaf
    cases domains with
    | nil => cases x <;> exact shape.elim
    | cons A domains =>
      cases x <;> try exact shape.elim
      case fvar d X =>
        obtain ⟨okd,shape⟩ := shape
        have ⟨fresh,nodup'⟩ : d ∉ args.map localDepth ∧ (args.map localDepth).Nodup := by
          simpa [localDepth] using nodup
        have restInputs : ∀ A ∈ domains, A.lbr = 0 := fun A h => inputs A (List.mem_cons_of_mem _ h)
        have closed := closeArgumentsLoose args domains terminal restInputs endpoint
        let C := closeArguments args domains terminal
        let idx' := fun d' => if d' = d then base else idx d'
        have reopened := walkedReopen n sub closedSub p idx d base (walkedAt n sub p idx A)
          (by omega) C closed
        have dsEq := spineDomainsErased M φ args.length _ _ (base+1) reopened
        have usedHead : ∀ d', usesLocal d' A = true →
            usesLocal d' (closeArguments (.fvar d X :: args) (A :: domains) terminal) = true := by
          intro d' h
          change (usesLocal d' A || usesLocal d' (abstractLocal d 0 C)) = true
          simp [h]
        have domEq : eval M φ σ ConLeche.ρ₀ (walkedAt n sub p idx A) = eval M' φ source ConLeche.ρ₀ (term n id A) := by
          have read := reading idx σ A changed framed List.mem_cons_self
          rw [termReindexValue n idx M' φ σ A,
            evalUsesLocal n id M' φ A _ source (fun d' h => (agree d' (usedHead d' h)).2)] at read
          exact read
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
        change ConLeche.SetModel.lamV (eval M' φ source ConLeche.ρ₀ (term n id A)) _ =
          lamTele (.cons (eval M φ σ ConLeche.ρ₀ (walkedAt n sub p idx A)) fun v =>
            recursiveArgumentTele (base+1) (recursiveSpineDomains M φ args.length (base+1)
              ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A))))
              (setF σ base v)) G
        rw [lamTele_cons,domEq]
        apply lamV_congr
        intro value member
        have agreeNext : ∀ d', usesLocal d' C = true →
            idx' d' < base+1 ∧ setF σ base value (idx' d') = setF source d value d' := by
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
        rw [dsEq]
        apply ih domains idx' (base+1) (setF σ base value) (setF source d value) (fun vs => G (value :: vs))
          shape restInputs (by omega) changedNext readingNext (frames σ base value framed lower) agreeNext
          (holds value member) nodup'
        intro vs idx'' source'' fits changed'' framed'' agree'' holds'' values'' outside'' erased
        apply leaf (value :: vs) idx'' source'' ?_ changed'' framed'' agree'' holds'' ?_ ?_ ?_
        · refine ⟨show value ∈ˢ eval M φ σ ConLeche.ρ₀ (walkedAt n sub p idx A) from domEq ▸ member,?_⟩
          change FitsS (recursiveArgumentTele (base+1) (recursiveSpineDomains M φ args.length (base+1)
            ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A))))
            (setF σ base value)) vs
          rw [dsEq]
          exact fits
        · have at_d : source'' d = value := by
            rw [outside'' d fresh]
            simp [setF]
          change source'' d :: argumentValues source'' args = value :: vs
          rw [at_d,values'']
        · intro d' notIn
          have notHead : d' ≠ d := fun h => notIn (by simp [h,localDepth])
          have notTail : d' ∉ args.map localDepth := fun h => notIn (by simp [localDepth] at h ⊢; exact Or.inr h)
          rw [outside'' d' notTail]
          simp [setF,notHead]
        · change ConLeche.Expr.ErasedEq (openRestE
            ((walkedAt n sub p idx (abstractLocal d 0 C)).instantiate1 (.fvar base (walkedAt n sub p idx A)))
            (base+1) args.length) _
          exact (openRestErased _ _ _ _ reopened).trans erased

/-- The value of an actual recursive row's call at a raw valuation of
the constructor's parameters and fields: the lambda over the generated
argument telescope of `recApplied` at the generated indices and the
field applied to the arguments. Its argument domains and indices are
family-free; `transfer` reads them in the generator's model `M` as in
the actual model. -/
theorem RecursiveCallInfo.callValue {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : opening.fields[info.position]? = some info.field)
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    (recAppliedBound : recApplied.fvb ≤ depth) (fieldsBound : arrayFvb opening.fields ≤ depth)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    (M : ConLeche.Name → List Nat → V)
    (transfer : ∀ x ∈ info.argumentDomains ++ info.indices, ∀ (idx : Nat → Nat) (τ : Nat → V),
      eval M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x) =
        eval m.M φ τ ConLeche.ρ₀ (term (declarationNames names b.recFormals) idx x))
    (ps fs : List V) (σ : Nat → V) (count : ps.length = params.length)
    (raw : argumentValues σ (params ++ opening.fields) = ps ++ fs)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted))
        (ps ++ fs.take info.position)) :
    let q := info.generated opening M φ ps fs
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.call) =
      lamTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id recApplied)) (q.is values)) (q.x values)) := by
  intro q
  let ns := declarationNames names b.recFormals
  let idx₀ := recursiveDepth params.length 1 opening.depths
  let sub := ConLeche.nestCanonSub [names.constant member.former.index]
    ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length
  let k := params.length+info.position
  let values := ps ++ fs.take info.position
  let base := info.argumentBase opening
  let frame := blockFrame params.length 1 ps [] (fs.take info.position)
  let body : Expr := .app (apps recApplied info.indices) (apps info.field info.arguments)
  have view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  have fieldValid : info.position < opening.fields.length := (List.getElem?_eq_some_iff.mp fieldHit).1
  have atAll : (opening.paramDomains ++ opening.fieldDomains)[k]? = some info.domain := by
    show (opening.paramDomains ++ opening.fieldDomains)[params.length+info.position]? = _
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact domainHit
  have rawLength : (ps ++ fs).length = (params ++ opening.fields).length := by
    rw [← raw]; simp [argumentValues]
  -- Each local of the parameters and fields holds its raw value.
  have rawAt : ∀ i x, (params ++ opening.fields)[i]? = some x →
      ∃ d A, x = .fvar d A ∧ opening.depths d = i ∧ σ d = (ps ++ fs).getD i empty := by
    intro i x hit
    obtain ⟨d,A,rfl,position⟩ := FieldOpeningAt.position opening.frame hit
    refine ⟨d,A,rfl,position,?_⟩
    have atRaw : (argumentValues σ (params ++ opening.fields))[i]? = some (σ d) := by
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
  -- (a) and (b): the closed lambda over the actual domains.
  have atField := opening.rawTelescope.fieldFormed m (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed
    (by simpa using shared) k info.domain atAll values fit
  have lengths : (opening.paramDomains ++ opening.fieldDomains).length = (params ++ opening.fields).length :=
    OpensWith.domainLength opening.rawTelescope
  have selectedCount : ((params ++ opening.fields).take k).length = k := by
    simp only [List.length_take,List.length_append]; omega
  have same := openedValuesSame ((params ++ opening.fields).take k) values emptyWorld ConLeche.σ₀ σ
    (fit.length_eq.trans selectedCount.symm)
    (by
      intro i x v hx hv
      have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp hx).1
      have atRaw : (params ++ opening.fields)[i]? = some x := by simpa [List.getElem?_take,before] using hx
      obtain ⟨d,A,rfl,_,value⟩ := rawAt i x atRaw
      refine ⟨d,A,rfl,?_⟩
      rw [value,List.getD_eq_getElem?_getD,← prefixAt i before,hv]
      rfl)
    (fun i impossible => impossible.elim)
  rw [closeLamValue ns m.M φ info.callShape σ,
    info.view.opens.annotatedLambdaValue m (agreementsAtFormals (Γ := Γ) ag b.recFormals) atField σ same body]
  -- (c): the walked argument telescope.
  obtain ⟨_,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpoint m
    (agreementsAtFormals (Γ := Γ) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view values fit
  have shape := view.opens.argDepths (fun q => opening.minimumDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  have nodup : (info.arguments.map localDepth).Nodup :=
    (orderedOfLocals info.view.order).increasing.imp (fun lt => Nat.ne_of_lt lt)
  have plainDomain : ∀ x ∈ info.argumentDomains, Occurs x [recursiveFamily b member] false :=
    info.view.independentDomains
  have baseBound : params.length+1+ctor.numFields ≤ base := Nat.le_max_left _ _
  have fieldCount := opening.fieldCount
  apply closedEndpointLambda ns sub (nestCanonSubClosed _ _ _) params.length M m.M φ
    (fun q => opening.minimumDepth ≤ q) idx₀ (fun _ => True) (params.length+1) (Nat.le_succ _)
    (fun _ _ _ _ _ => trivial) (fun _ => True) info.terminal endpoint body
    info.arguments info.argumentDomains idx₀ base frame σ _ shape inputs (by omega)
    (fun q h => (h rfl).elim)
    (by
      intro idx' σ' e _ _ mem
      rw [plainWalkedValue injective params.length idx' (plainDomain e mem)]
      exact transfer e (List.mem_append_left _ mem) idx' σ')
    trivial
    (by
      intro q used
      have early := below q used
      refine ⟨?_,?_⟩
      · simp only [idx₀,recursiveDepth]
        split <;> omega
      · change blockFrame params.length 1 ps [] (fs.take info.position)
          (recursiveDepth params.length 1 opening.depths q) = σ q
        rw [recursiveFramePullback params.length 1 ps [] _ count opening.depths q]
        have valid : opening.depths q < (params ++ opening.fields).length := by
          simp only [List.length_append]; omega
        obtain ⟨d,A,eq,position,value⟩ := rawAt (opening.depths q) _
          (List.getElem?_eq_getElem valid)
        have dq : d = q := opening.injective position
        subst dq
        rw [value,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,prefixAt _ early])
    (openedEndpointTrue ns m.M φ _ _ σ) nodup
  intro vs idx' source' _ changed _ agreeT _ argValues outside erased
  obtain ⟨keep,indicesAt,argumentsAt⟩ := info.leafValues opening injective minimum M m.M φ
    (fun x mem => transfer x (List.mem_append_right _ mem)) ps fs σ vs idx' source' changed agreeT
    argValues outside erased
  -- The selected field and its arguments.
  obtain ⟨fd,FA,fieldForm,_,fieldValue⟩ := rawAt (params.length+info.position) info.field
    (by rw [List.getElem?_append_right (by omega)]; simpa using fieldHit)
  have fieldBound : info.field.fvb ≤ depth :=
    Nat.le_trans (memberFvbBound (List.mem_of_getElem? fieldHit)) fieldsBound
  have fieldAt : eval m.M φ source' ConLeche.ρ₀ (term ns id info.field) = fs.getD info.position empty := by
    rw [keep _ fieldBound,fieldForm]
    change σ fd = _
    rw [fieldValue]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      show params.length+info.position-ps.length = info.position by omega]
  change eval m.M φ source' ConLeche.ρ₀ (term ns id body) = _
  simp only [body,term,eval_app,apps]
  rw [RecursorProof.translateApps,RecursorProof.translateApps,eval_mkAppN_appList,eval_mkAppN_appList,
    List.map_map,List.map_map,keep recApplied recAppliedBound,← indicesAt,fieldAt]
  change app _ (appList _ (info.arguments.map (fun x => eval m.M φ source' ConLeche.ρ₀ (term ns id x)))) = _
  rw [argumentsAt]
  rfl

/-- `callValue` with its model transfer read from reference
resolution: the generator's model and the actual model agree on an
environment in which the row's argument domains and indices resolve. -/
theorem RecursiveCallInfo.callValueOfRefs {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (fieldHit : opening.fields[info.position]? = some info.field)
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    (recAppliedBound : recApplied.fvb ≤ depth) (fieldsBound : arrayFvb opening.fields ≤ depth)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    (M : ConLeche.Name → List Nat → V) {E₀ : ConLeche.Env} (agree : AgreeOn E₀ M m.M)
    (refs : ∀ x ∈ info.argumentDomains ++ info.indices,
      (term (declarationNames names b.recFormals) id x).constsResolve E₀ = true)
    (ps fs : List V) (σ : Nat → V) (count : ps.length = params.length)
    (raw : argumentValues σ (params ++ opening.fields) = ps ++ fs)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted))
        (ps ++ fs.take info.position)) :
    let q := info.generated opening M φ ps fs
    eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id info.call) =
      lamTele q.tele (fun values => app (appList
        (eval m.M φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals) id recApplied)) (q.is values)) (q.x values)) :=
  info.callValue opening injective annotation minimum fieldHit domainHit recAppliedBound fieldsBound
    m ag φ formed shared M
    (fun x mem idx _ => eval_congr_M agree ConLeche.ρ₀
      ((termResolveReindex _ E₀ idx x).trans (refs x mem)))
    ps fs σ count raw fit

end VLean.Core.Families
