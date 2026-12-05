import Proof.Families.MutualCallReadout
import Proof.Families.MutualTeleAcc
import Proof.Families.MutualWalkedIndexFit
import Proof.Families.RecursiveCallData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

private theorem mutualAppArgsFold (head : ConLeche.Expr) (args : List ConLeche.Expr) :
    (head.mkAppN args).getAppArgs = head.getAppArgs ++ args := by
  induction args generalizing head with
  | nil => simp [ConLeche.Expr.mkAppN]
  | cons a args ih =>
    change ((ConLeche.Expr.app head a).mkAppN args).getAppArgs = _
    rw [ih]
    simp [ConLeche.Expr.getAppArgs,List.append_assoc]

/-- The selected endpoint's syntactic arguments are precisely the callee
indices at the hole of the target member. They read no member hole. -/
theorem MutualOpening.callTarget {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count)
    (base : Nat) (fresh : L.params.length + b.members.length ≤ base) :
    let endpoint := openRestE (opening.walkedTerm (closeArguments args domains terminal)) base args.length
    t < b.members.length ∧
      endpoint = ConLeche.Expr.mkAppN (.fvar (L.params.length + t) (.sort .zero)) endpoint.getAppArgs ∧
      endpoint.getAppArgs.length = count ∧
      ∀ index ∈ endpoint.getAppArgs,
        index.nestOcc [] L.params.length (L.params.length + b.members.length) = false := by
  intro endpoint
  obtain ⟨lt,ds,indices,strip,len,clear⟩ :=
    opening.targetSpine injective distinct opening.parameterDepthBound view target
  obtain ⟨output,eq,length,absent⟩ := openRestRangeTarget (L.params.length + t) L.params.length
    (L.params.length + b.members.length) args.length base _ ds indices strip clear fresh
  have atArgs : endpoint.getAppArgs = output := by
    change (openRestE _ base args.length).getAppArgs = output
    rw [eq,mutualAppArgsFold]; rfl
  exact ⟨lt,by rw [atArgs]; exact eq,atArgs ▸ length.trans len,by rwa [atArgs]⟩

variable {V : Type _} [ConLeche.SetTheory V]

/-- The complete function-field domain using the endpoint's explicit
argument expressions at the target member's hole. -/
theorem MutualOpening.callDomain {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count)
    (base : Nat) (fresh : L.params.length + b.members.length ≤ base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ : Nat → V) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    evalF M φ e σ =
      piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e) σ)
        (fun values => appList (σ (L.params.length + t))
          ((openRestE e base args.length).getAppArgs.map
            (fun index => evalF M φ index (ConLeche.Model.Rules.setFList σ base values)))) := by
  intro e
  obtain ⟨lt,ds,indices,strip,_,_⟩ :=
    opening.targetSpine injective distinct opening.parameterDepthBound view target
  have spine : (e.stripPis args.length).isSome = true := by rw [strip]; rfl
  have endpoint := (opening.callTarget injective distinct view target base fresh).2.1
  rw [recursiveSpineValue M φ args.length base e spine scope]
  have read : evalF M φ (openRestE e base args.length) =
      holeAppF (L.params.length + t) ((openRestE e base args.length).getAppArgs.map (evalF M φ)) := by
    rw [endpoint]
    funext τ
    simp only [evalF,eval_mkAppN_appList,eval_fvar,holeAppF,List.map_map]
    rw [← endpoint]
    rfl
  rw [read,recursivePiHoleAsTele base _ (L.params.length + t) _ σ (by omega)]
  simp only [List.map_map]
  rfl

/-- Fix the call's telescope and index readings at the same prefix with
an empty hole list. They then describe the field at every candidate. -/
theorem MutualOpening.callDomainAtPrefix {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    {j : Nat} {domain terminal cursor : Expr} {args domains : List Expr} {t count : Nat}
    (view : MutualFieldView opening.annotation G b L.params opening.minimumDepth
      domain terminal args domains cursor)
    (target : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) L.params count)
    (hit : cl.walked[j]? = some (closeArguments args domains terminal))
    (base : Nat) (fresh : L.params.length + b.members.length ≤ base)
    (scope : (opening.walkedTerm (closeArguments args domains terminal)).fvarsBelow base)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps prior hs : List V) :
    let e := opening.walkedTerm (closeArguments args domains terminal)
    let frame := blockFrame L.params.length b.members.length ps [] prior
    evalF M φ e (blockFrame L.params.length b.members.length ps hs prior) =
      piTele (recursiveArgumentTele base (recursiveSpineDomains M φ args.length base e) frame)
        (fun values => appList (hs.getD t empty)
          ((openRestE e base args.length).getAppArgs.map
            (fun index => evalF M φ index (ConLeche.Model.Rules.setFList frame base values)))) := by
  intro e frame
  let p := L.params.length
  let K := b.members.length
  let R : FrameRel V := fun σ τ => ∀ q, ¬ (p ≤ q ∧ q < p+K) → σ q = τ q
  have agrees : R.AgreesOff (fun q => p ≤ q ∧ q < p+K) := fun _ _ h => h
  obtain ⟨ds,last,strip,invariant⟩ := opening.argumentDomainInvariants injective hit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have withoutHoles : ∀ D ∈ ds, ∀ ρ,
      InvOnF (fun q => ¬ (p ≤ q ∧ q < p+K)) (fun σ => eval M φ σ ρ D) := by
    intro D mem ρ
    exact (invariant D mem ρ).mono (fun q allowed => allowed.1)
  have inputs := recursiveSpineInputs M φ (fun q => p ≤ q ∧ q < p+K)
    args.length base e last ds strip withoutHoles (fun q before => by omega) R agrees
  let source := blockFrame p K ps hs prior
  have same : R source frame := liftRelAgreesOff p K ps prior (fun _ _ => True)
    source frame ⟨hs,[],trivial,rfl,rfl⟩
  have lt := (opening.callTarget injective distinct view target base fresh).1
  rw [opening.callDomain injective distinct view target base fresh scope M φ source]
  have hole : source (p + t) = hs.getD t empty := by
    change blockFrame p K ps hs prior (p + t) = _
    rw [blockFrame_hole (Nat.le_add_right _ _) (by omega),Nat.add_sub_cancel_left]
  rw [hole]
  apply piTele_congr_tele (recursiveArgumentTeleEq R (fun _ => True) base _ inputs source frame same)
  intro values fits
  congr 1
  apply List.map_congr_left
  intro index mem
  exact constOnF_of_nestOcc agrees ((opening.callTarget injective distinct view target base fresh).2.2.2 index mem)
    _ _ (setFListAgreesOff _ source frame same base values)

/-- The call's argument slots lie above the parameters, every member hole,
every constructor field and every free variable of its walked expression. -/
def MutualCallInfo.argumentBase {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names) : Nat :=
  max (L.params.length + b.members.length + c.numFields)
    (opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)).fvarRange

/-- The generated recursive-call hypothesis of one actual row, targeting
its own member hole. Its telescope and indices are read at empty holes. -/
noncomputable def MutualCallInfo.generated {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V) : GenIh V :=
  let e := opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)
  let base := info.argumentBase opening
  let ds := recursiveSpineDomains M φ info.arguments.length base e
  let frame := blockFrame L.params.length b.members.length ps [] (fs.take info.position)
  { t := info.targetIndex, n := ds.length, tele := recursiveArgumentTele base ds frame,
    is := fun values => (openRestE e base info.arguments.length).getAppArgs.map
      (fun index => evalF M φ index (ConLeche.Model.Rules.setFList frame base values)),
    x := fun values => appList (fs.getD info.position empty) values }

/-- The generated call reads exactly its checked field's walked domain at
every candidate hole list, through the hole of its target member. -/
theorem MutualCallInfo.generatedDomain {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (hit : cl.walked[info.position]? = some (closeArguments info.arguments info.argumentDomains info.terminal))
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs hs : List V) :
    let q := info.generated opening M φ ps fs
    evalF M φ (opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal))
      (blockFrame L.params.length b.members.length ps hs (fs.take info.position)) =
        piTele q.tele (fun values => appList (hs.getD q.t empty) (q.is values)) := by
  intro q
  subst sameParams
  have view : MutualFieldView opening.annotation Γ b L.params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  apply opening.callDomainAtPrefix injective distinct view info.result hit (info.argumentBase opening)
  · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  · exact ConLeche.Expr.fvarsBelow_iff.mpr (Nat.le_max_right _ _)

/-- Index readings chosen at the empty-hole frame still fit the target
member at every sized candidate, using the checked endpoint of the same
field view. -/
theorem MutualCallInfo.generatedIndexFit {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (walkedHit : cl.walked[info.position]? =
      some (closeArguments info.arguments info.argumentDomains info.terminal))
    (domainHit : cl.domains[info.position]? = some info.domain)
    (valid : info.position < c.numFields)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b names).contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps fs : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k)
    (sized : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted))
        (ps ++ fs.take info.position)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let q := info.generated opening M φ ps fs
    ∀ values, FitsS q.tele values → FitsS (d.ids q.t φ ps) (q.is values) := by
  intro d q values fits
  subst sameParams
  have view : MutualFieldView opening.annotation Γ b L.params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  let p := L.params.length
  let K := b.members.length
  let e := opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)
  let base := info.argumentBase opening
  let ds := recursiveSpineDomains M φ info.arguments.length base e
  let source := blockFrame p K ps [] (fs.take info.position)
  let candidate := blockFrame p K ps (d.toLfp.holes φ ps X) (fs.take info.position)
  let R : FrameRel V := fun σ τ => ∀ z, ¬ (p ≤ z ∧ z < p+K) → σ z = τ z
  have off : R.AgreesOff (fun z => p ≤ z ∧ z < p+K) := fun _ _ h => h
  have related : R source candidate := liftRelAgreesOff p K ps (fs.take info.position)
    (fun _ _ => True) source candidate ⟨[],d.toLfp.holes φ ps X,trivial,rfl,rfl⟩
  obtain ⟨raw,last,strip,invariant⟩ := opening.argumentDomainInvariants injective walkedHit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have bound : p + K + c.numFields ≤ base := Nat.le_max_left _ _
  have input := recursiveSpineInputs M φ (fun z => p ≤ z ∧ z < p+K)
    info.arguments.length base e last raw strip
    (fun D mem ρ => (invariant D mem ρ).mono (fun _ allowed => allowed.1))
    (fun z before => by omega) R off
  have candidateFit := (recursiveArgumentTeleEq R (fun _ => True) base ds input source candidate related).fitsS_iff.mp fits
  have reached := recursiveArgumentReach base ds candidate values candidateFit
  have parameters : d.nP = p := numParams.symm
  have members : d.k = K := mutualBlockData_k M b names normalized result isorts
  have reached' : SpineReach base ds (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) (fs.take info.position))
      (ConLeche.Model.Rules.setFList candidate base values) := by
    simpa only [parameters,members] using reached
  have fitIndices := opening.walkedIndexFit injective numParams m ag φ formed shared domainHit
    (by simpa only [MutualOpening.minimumDepth] using view) info.memberAt info.result
    M normalized result isorts agree literals ps (fs.take info.position) X count read sized fit base
    (by omega) _ reached'
  have sameValues : q.is values = (openRestE e base info.arguments.length).getAppArgs.map
      (fun index => evalF M φ index (ConLeche.Model.Rules.setFList candidate base values)) := by
    apply List.map_congr_left
    intro index mem
    exact constOnF_of_nestOcc off ((opening.callTarget injective distinct view info.result base
      (by omega)).2.2.2 index mem)
      _ _ (setFListAgreesOff _ source candidate related base values)
  change FitsS (d.ids info.targetIndex φ ps) (q.is values)
  rw [sameValues]
  exact fitIndices

end VLean.Core.Families
