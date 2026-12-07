import Proof.Families.MutualArgumentInvariance
import Proof.Families.RecursivePrefixNormalization
import Proof.Families.RecursiveWalkUniform

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The selected interpretation of one field in the mutual constructor
fold. The recursive case retains its target member and the local marked
recursive. -/
inductive MutualFieldWalk (ann : Nat → Option Nat) (Γ : Context) (b : Block)
    (params : List Expr) (depth : Nat) (recursiveFields : List Expr) (field : Expr) : Expr → Expr → Type
  | plain (domain : Expr) (absent : Occurs domain (blockHeads b) false) :
      MutualFieldWalk ann Γ b params depth recursiveFields field domain domain
  | erased (domain terminal cursor : Expr) (args domains : List Expr)
      (view : MutualFieldView ann Γ b params depth domain terminal args domains cursor)
      (absent : Occurs terminal (blockHeads b) false) :
      MutualFieldWalk ann Γ b params depth recursiveFields field domain (closeArguments args domains terminal)
  | recursive (domain terminal cursor : Expr) (args domains indices : List Expr)
      (t : Nat) (target : Member)
      (view : MutualFieldView ann Γ b params depth domain terminal args domains cursor)
      (member : b.members[t]? = some target)
      (shape : terminal = apps (recursiveFamily b target) (params ++ indices))
      (result : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) params target.numIndices)
      (marked : field ∈ recursiveFields) :
      MutualFieldWalk ann Γ b params depth recursiveFields field domain (closeArguments args domains terminal)

def MutualFieldWalk.widen {ann Γ b params depth recursiveFields field domain walked}
    (walk : MutualFieldWalk ann Γ b params depth recursiveFields field domain walked)
    {more : List Expr} (included : ∀ x ∈ recursiveFields, x ∈ more) :
    MutualFieldWalk ann Γ b params depth more field domain walked := by
  cases walk with
  | plain absent => exact .plain domain absent
  | erased terminal cursor args domains view absent => exact .erased domain terminal cursor args domains view absent
  | recursive terminal cursor args domains indices t target view member shape result marked =>
    exact .recursive domain terminal cursor args domains indices t target view member shape result (included _ marked)

private theorem getSnoc {α : Type _} {xs : List α} {last x : α} {i : Nat}
    (hit : (xs ++ [last])[i]? = some x) :
    (i < xs.length ∧ xs[i]? = some x) ∨ (i = xs.length ∧ x = last) := by
  by_cases earlier : i < xs.length
  · exact Or.inl ⟨earlier,by rwa [List.getElem?_append_left earlier] at hit⟩
  · have valid := (List.getElem?_eq_some_iff.mp hit).1
    have atEnd : i = xs.length := by simp only [List.length_append,List.length_singleton] at valid; omega
    subst i
    exact Or.inr ⟨rfl,by simpa using hit.symm⟩

theorem MutualFieldsWith.domainLength {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    domains.length = fields.length := by
  induction fold <;> simp_all

/-- Every actual constructor field has exactly the walk recorded by the
mutual fold, with field, domain and walked positions kept aligned. -/
theorem MutualFieldsWith.fieldWalkAt {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    ∀ (i : Nat) (x D W : Expr), fields[i]? = some x → domains[i]? = some D → walked[i]? = some W →
      Nonempty (MutualFieldWalk ann Γ b params depth recursiveFields x D W) := by
  induction fold with
  | nil => simp
  | plain fs ds hs cs ws rs x domain bit prev absent ih =>
    intro i y D W fieldAt domainAt walkedAt
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y D W fieldAt
        (by rwa [List.getElem?_append_left (prev.domainLength ▸ lt)] at domainAt)
        (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
    · have eqD : D = domain := by simpa [prev.domainLength] using domainAt.symm
      have eqW : W = domain := by simpa [prev.walkedLength.1] using walkedAt.symm
      subst D; subst W
      exact ⟨.plain domain absent⟩
  | erased fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih =>
    intro i y D W fieldAt domainAt walkedAt
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y D W fieldAt
        (by rwa [List.getElem?_append_left (prev.domainLength ▸ lt)] at domainAt)
        (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
    · have eqD : D = domain := by simpa [prev.domainLength] using domainAt.symm
      have eqW : W = closeArguments args argumentDomains terminal := by
        simpa [prev.walkedLength.1] using walkedAt.symm
      subst D; subst W
      exact ⟨.erased domain terminal cursor args argumentDomains view absent⟩
  | recursive fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit t target motive prev view member motiveAt shape result hyp recur ih =>
    intro i y D W fieldAt domainAt walkedAt
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · obtain ⟨walk⟩ := ih i y D W fieldAt
        (by rwa [List.getElem?_append_left (prev.domainLength ▸ lt)] at domainAt)
        (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
      exact ⟨walk.widen (fun x mem => List.mem_append_left _ mem)⟩
    · have eqD : D = domain := by simpa [prev.domainLength] using domainAt.symm
      have eqW : W = closeArguments args argumentDomains terminal := by
        simpa [prev.walkedLength.1] using walkedAt.symm
      subst D; subst W
      exact ⟨.recursive domain terminal cursor args argumentDomains indices t target view member shape result
        (List.mem_append_right _ List.mem_cons_self)⟩

/-- At every formed valuation the raw field type equals the selected
walked Pi spine of a mutual field view. -/
theorem MutualFieldView.walkedValue {ann Γ b params depth domain terminal args domains cursor}
    (view : MutualFieldView ann Γ b params depth domain terminal args domains cursor)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ domain) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
      eval m.M φ σ ConLeche.ρ₀ (term n w.index (closeArguments args domains terminal)) := by
  let source := fun d => σ (w.index d)
  have raw := view.opens.rawActualValue view.reduces m ag formed source (fun _ _ => rfl)
  obtain ⟨inputs,scope,frame⟩ := view.opens.actualDomainFrames m ag w formed.scope formed.frame
  let after := openedWorld w args
  have terminalFrame : Frame after.depth (term n after.index terminal) := by
    rcases view.reduces with rfl | red
    · exact frame
    · let r : Reindexing := ⟨after.available,after.index,after.depth,after.below,after.ordered⟩
      exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag r).1 _ _ red scope frame).1
  have terminalLoose : terminal.lbr = 0 := by
    have bound := ConLeche.Expr.looseBVarsBounded_iff.mp terminalFrame.2.1
    rw [boundedTerm] at bound
    omega
  have closed := closeArgumentsValue n id Function.injective_id m.M φ ConLeche.ρ₀
    args domains terminal inputs terminalLoose source
  calc
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
        eval m.M φ source ConLeche.ρ₀ (term n id domain) := termReindexValue n w.index m.M φ σ domain _
    _ = openedPiValue n id m.M φ ConLeche.ρ₀ source args domains terminal := raw
    _ = eval m.M φ source ConLeche.ρ₀ (term n id (closeArguments args domains terminal)) := closed.symm
    _ = eval m.M φ σ ConLeche.ρ₀ (term n w.index (closeArguments args domains terminal)) :=
      (termReindexValue n w.index m.M φ σ (closeArguments args domains terminal) _).symm

/-- Each selected interpretation preserves its raw field's value at a
formed valuation. -/
theorem MutualFieldWalk.value {ann Γ b params depth recursiveFields field domain walked}
    (walk : MutualFieldWalk ann Γ b params depth recursiveFields field domain walked)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ domain) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
      eval m.M φ σ ConLeche.ρ₀ (term n w.index walked) := by
  cases walk with
  | plain => rfl
  | erased terminal cursor args domains view absent => exact view.walkedValue m ag formed
  | recursive terminal cursor args domains indices t target view => exact view.walkedValue m ag formed

/-- Ordinary fields need no recursive support; a recursive function field
uses its actual walked Pi spine to glue supports over the arguments. -/
noncomputable def MutualFieldWalk.support {ann Γ b params depth recursiveFields field domain walked}
    (walk : MutualFieldWalk ann Γ b params depth recursiveFields field domain walked)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w base : Nat) (selected : ConLeche.Expr) : (Nat → V) → V := by
  cases walk with
  | plain => exact fun _ => ConLeche.SetTheory.empty
  | erased => exact fun _ => ConLeche.SetTheory.empty
  | recursive terminal cursor args domains indices t target view =>
    exact recursiveSpineBound M φ w base args.length selected

theorem MutualFieldWalk.supportInvariant {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (nameInjective : Function.Injective names.constant) {j : Nat} {field domain walked : Expr}
    (hit : cl.walked[j]? = some walked) {ann : Nat → Option Nat} {Γ : Context} {depth : Nat}
    (walk : MutualFieldWalk ann Γ b L.params depth cl.recursiveFields field domain walked)
    (base : Nat) (later : L.params.length+b.members.length+j ≤ base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) :
    InvOnF (RecursiveBoundLevels L.params.length b.members.length
      (ordinaryField cl.fields cl.recursiveFields) j)
      (walk.support M φ w base (opening.walkedTerm walked)) := by
  cases walk with
  | plain => exact InvOnF.const _ _
  | erased => exact InvOnF.const _ _
  | recursive terminal cursor args domains indices t target view =>
    exact opening.argumentBoundInvariant nameInjective hit
      (view.opens.walkedArgumentDomains view.independentDomains) base later M φ w

/-- Read the checked raw and selected walked field at the same fitting
prefix of the full constructor telescope. -/
theorem OpensWith.mutualFieldWalkValue {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D W : Expr} (hit : domains[k]? = some D)
    {b params depth recursiveFields field}
    (walk : MutualFieldWalk ann Γ b params depth recursiveFields field D W)
    (values : List V)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ k ConLeche.ρ₀ (term n emptyWorld.index t)) values) :
    eval m.M φ (fun i => values.getD i empty) ConLeche.ρ₀ (term n idx D) =
      eval m.M φ (fun i => values.getD i empty) ConLeche.ρ₀ (term n idx W) := by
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
  have available : ∀ d, usesLocal d W = true → current.available d := by
    cases walk with
    | plain => exact fun d h => Scoped.localUse atField.scope h
    | erased terminal cursor args domains view absent =>
      exact view.opens.walkedAvailable view.reduces m ag current atField.scope
    | recursive terminal cursor args domains indices t target view =>
      exact view.opens.walkedAvailable view.reduces m ag current atField.scope
  calc
    eval m.M φ (fun i => values.getD i empty) ConLeche.ρ₀ (term n idx D) =
        eval m.M φ source ConLeche.ρ₀ (term n id D) := termReindexValue n idx m.M φ _ D _
    _ = eval m.M φ compact ConLeche.ρ₀ (term n current.index D) :=
      (readAvailable current n m.M φ compact source D ConLeche.ρ₀ same
        (fun d h => Scoped.localUse atField.scope h)).symm
    _ = eval m.M φ compact ConLeche.ρ₀ (term n current.index W) := walk.value m ag atField
    _ = eval m.M φ source ConLeche.ρ₀ (term n id W) :=
      readAvailable current n m.M φ compact source W ConLeche.ρ₀ same available
    _ = eval m.M φ (fun i => values.getD i empty) ConLeche.ρ₀ (term n idx W) :=
      (termReindexValue n idx m.M φ (fun i => values.getD i empty) W _).symm

/-- Every selected mutual field is uniform over the whole block at the
same parameters as its raw constructor. -/
theorem MutualFieldWalk.uniform {ann Γ b params depth recursiveFields field domain walked}
    (walk : MutualFieldWalk ann Γ b params depth recursiveFields field domain walked)
    (earlier : arrayFvb params ≤ depth) :
    Uniform walked (blockHeads b) params (universes b.numUniverses b.large.toNat) := by
  cases walk with
  | plain absent => exact .uniform_plain _ _ _ _ absent
  | erased terminal cursor args domains view absent =>
    exact .uniform_plain _ _ _ _ (closeArgumentsAbsent args domains terminal view.independentDomains absent)
  | recursive terminal cursor args domains indices t target view member shape result marked =>
    apply closeArgumentsUniform args domains terminal view.independentDomains (indAppUniform result)
    intro d A mem p atParam
    have bound := localsAfterDepth view.order mem
    change depth ≤ d at bound
    exact localClearAbove p d (Nat.le_trans (memberFvbBound atParam) (Nat.le_trans earlier bound))

end VLean.Core.Families
