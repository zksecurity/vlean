import Proof.Families.MutualWalkCandidate
import Proof.Families.RecursiveEndpointFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- `OpensWith.fieldEndpoint` for any field view: it uses only the view's
argument opening and endpoint reduction. -/
theorem OpensWith.fieldEndpointOf {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D : Expr} (hit : domains[k]? = some D)
    {terminal cursor : Expr} {args argDomains : List Expr}
    (opens : Opens ann Γ false 0 D args argDomains cursor) (reduces : Reduces Γ cursor terminal)
    (values : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ k ConLeche.ρ₀ (term n emptyWorld.index t)) values) :
    OpenedEndpointTyped n m.M φ (fun d => values.getD (idx d) empty) args argDomains terminal ∧
      (∀ d, usesLocal d (closeArguments args argDomains terminal) = true → idx d < k) ∧
      (∀ A ∈ argDomains, A.lbr = 0) ∧ terminal.lbr = 0 := by
  let source := fun d => values.getD (idx d) empty
  let current := openedWorld emptyWorld (vars.take k)
  let compact := openedValues ConLeche.σ₀ 0 values
  have atField := opening.fieldFormed m ag formed shared k D hit values fit
  have lengths : domains.length = vars.length := OpensWith.domainLength opening
  have valid : k < vars.length := lengths ▸ (List.getElem?_eq_some_iff.mp hit).1
  have selectedCount : (vars.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt valid)]
  have same : ∀ d, current.available d → compact (current.index d) = source d := by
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
  have typed := opens.terminalTyped reduces m ag atField source same
  have available := opens.walkedAvailable reduces m ag current atField.scope
  obtain ⟨inputs,scope,frame⟩ := opens.actualDomainFrames m ag current atField.scope atField.frame
  let after := openedWorld current args
  have terminalFrame : Frame after.depth (term n after.index terminal) := by
    rcases reduces with rfl | red
    · exact frame
    · let r : Reindexing := ⟨after.available,after.index,after.depth,after.below,after.ordered⟩
      exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag r).1 _ _ red scope frame).1
  have terminalLoose : terminal.lbr = 0 := by
    have bound := ConLeche.Expr.looseBVarsBounded_iff.mp terminalFrame.2.1
    rw [boundedTerm] at bound
    omega
  refine ⟨typed,?_,inputs,terminalLoose⟩
  intro d used
  rcases openedWorldAvailable (vars.take k) emptyWorld d (available d used) with impossible | ⟨i,A,atTake⟩
  · exact impossible.elim
  · have before : i < k := selectedCount ▸ (List.getElem?_eq_some_iff.mp atTake).1
    have atRaw : vars[i]? = some (.fvar d A) := by simpa [List.getElem?_take,before] using atTake
    obtain ⟨d',A',eq,position⟩ := positions i _ atRaw
    obtain ⟨rfl,rfl⟩ := Expr.fvar.inj eq
    omega

/-- The candidate reading of a term uniform over the whole block, at a
renumbering that may move argument locals beyond the parameter depths. -/
theorem MutualOpening.candidateReadingAt {b L i member c cl G n}
    (opening : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (numParams : L.params.length = b.numParams)
    {e : Expr} (uniform : Uniform e (blockHeads b) L.params (universes b.numUniverses b.large.toNat))
    (idx : Nat → Nat)
    (moved : ∀ d, idx d ≠ recursiveDepth L.params.length b.members.length opening.depths d →
      max (arrayFvb cl.fields) (arrayFvb L.prefixVars) ≤ d)
    {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b n).contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (M' (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    let σ := blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior
    eval M φ σ ConLeche.ρ₀ (walkedAt (declarationNames n b.recFormals)
      (ConLeche.nestCanonSub (blockFormerNames b n)
        ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length) L.params.length idx e) =
      eval M' φ σ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx e) := by
  intro d σ
  let ns := declarationNames n b.recFormals
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp opening.memberAt).1
  have canonical : L.params.map (fun x => (term ns idx x).eraseFVarTys) = ConLeche.nestPhs L.params.length := by
    rw [← FieldOpeningAt.parametersCanonicalK opening.frame b.members.length]
    apply List.map_congr_left
    intro x member
    apply termErasedCongr
    intro q used
    apply Classical.byContradiction
    intro different
    have far := moved q different
    have near := Nat.lt_of_lt_of_le (usesLocalBelow q x used)
      (Nat.le_trans (memberFvbBound member) opening.parameterDepthBound)
    omega
  have namesD : d.names = blockFormerNames b n := mutualBlockData_names M b n normalized result isorts
  have kD : d.k = b.members.length := mutualBlockData_k M b n normalized result isorts
  have levelsD : d.lps = familyFormals b.numUniverses :=
    mutualBlock_lps b n normalized result (by omega)
  have named : memberNames ns (blockHeads b) = d.names := by
    rw [namesD]; exact memberNames_blockHeads b ns
  have arity : L.params.length = d.nP := numParams
  have familyLevels : (universes b.numUniverses b.large.toNat).map (VLean.CoreSoundness.level ns) =
      d.lps.map ConLeche.Level.param := by rw [levelsD]; exact selectedFormals b n
  have numNames : d.names.length = d.k := by rw [namesD,kD]; simp [blockFormerNames]
  have equation := uniformCandidateReading uniform ns idx injective d named familyLevels arity
    numNames canonical M M' (by rw [namesD]; exact agree) literals φ ps prior X count (by
      intro k valid
      rw [kD] at valid
      have name : d.names.getD k .anonymous = n.constant b.members[k].former.index := by
        rw [namesD]; simp [blockFormerNames,List.getD_eq_getElem?_getD,valid]
      rw [name,levelsD]
      exact read k valid) ConLeche.ρ₀
  dsimp only [σ]
  rw [← arity] at equation ⊢
  rw [namesD,levelsD] at equation
  exact equation

/-- The selected endpoint of a walked function field of a mutual
constructor is a type at every frame reached from a fitting candidate
prefix by fitting walked argument values. The fit is the raw constructor
fit at that prefix. -/
theorem MutualOpening.endpointFramesTyped {b L i member c cl G n}
    (opening : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (numParams : L.params.length = b.numParams)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements G.1 G.2 n env) (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted)
    (shared : SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params)
    {position : Nat} {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : cl.domains[position]? = some domain)
    (view : MutualFieldView opening.annotation G b L.params (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
      domain terminal args argDomains cursor)
    (uniform : Uniform terminal (blockHeads b) L.params (universes b.numUniverses b.large.toNat))
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b n).contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (m.M (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+position) ConLeche.ρ₀
      (term (declarationNames n b.recFormals) emptyWorld.index cl.shifted)) (ps ++ prior))
    (base : Nat) (later : L.params.length+b.members.length+position ≤ base) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ τ, SpineReach base (recursiveSpineDomains M φ args.length base W)
        (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior) τ →
      IsTy (evalF M φ (openRestE W base args.length) τ) := by
  intro d W
  let ns := declarationNames n b.recFormals
  let K := b.members.length
  let minDepth := max (arrayFvb cl.fields) (arrayFvb L.prefixVars)
  let idx₀ := recursiveDepth L.params.length K opening.depths
  let sub := ConLeche.nestCanonSub (blockFormerNames b n)
    ((familyFormals b.numUniverses).map ConLeche.Level.param) L.params.length
  have size : ps.length = L.params.length := count.trans numParams.symm
  have parameters : d.nP = L.params.length := numParams.symm
  have members : d.k = K := mutualBlockData_k M b n normalized result isorts
  have atAll : (cl.paramDomains ++ cl.domains)[L.params.length+position]? = some domain := by
    rw [← opening.paramDomainCount,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact hit
  obtain ⟨typed,below,inputs,endpoint⟩ := opening.rawTelescope.fieldEndpointOf m
    (agreementsAtFormals (Γ := G) ag b.recFormals) formed (by simpa using shared) opening.depths
    (fun j x h => FieldOpeningAt.position opening.frame h) atAll view.opens view.reduces (ps ++ prior) fit
  let P : (Nat → V) → Prop := fun σ => ∃ prior', σ = blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior'
  have frames : ∀ σ j x, P σ → L.params.length+K ≤ j → P (setF σ j x) := by
    rintro σ j x ⟨prior',rfl⟩ beyond
    exact blockFrameSet d.nP d.k ps _ prior' j x (by rw [parameters,members]; exact beyond)
  have shape := view.opens.argDepths (fun q => minDepth ≤ q)
    (fun x member => localsAfterDepth view.order member)
  apply closedEndpointTyped ns sub (nestCanonSubClosed _ _ _) L.params.length M m.M φ
    (fun q => minDepth ≤ q) idx₀ P (L.params.length+K) (Nat.le_add_right _ _) frames terminal endpoint
    args argDomains idx₀ base (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior)
    (fun q => (ps ++ prior).getD (opening.depths q) empty) shape inputs (by omega) (fun q h => (h rfl).elim)
  · intro idx' σ' e moved framed mem
    obtain ⟨prior',rfl⟩ := framed
    have uniformE : Uniform e (blockHeads b) L.params (universes b.numUniverses b.large.toNat) := by
      rcases List.mem_cons.mp mem with rfl | inside
      · exact uniform
      · exact .uniform_plain _ _ _ _ (view.independentDomains e inside)
    exact opening.candidateReadingAt injective numParams uniformE idx' moved M m.M normalized result isorts
      agree literals φ ps prior' X count read
  · exact ⟨prior,rfl⟩
  · intro q used
    have early := below q used
    refine ⟨?_,?_⟩
    · simp only [idx₀,recursiveDepth]
      split <;> omega
    · change blockFrame d.nP d.k ps _ prior (recursiveDepth L.params.length K opening.depths q) = _
      rw [parameters,members]
      exact recursiveFramePullback L.params.length K ps _ prior size opening.depths q
  · exact typed

end VLean.Core.Families
