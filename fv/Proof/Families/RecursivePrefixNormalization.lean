import Proof.Families.RecursivePrefixFormation
import Proof.Families.RecursivePrefixValues
import Proof.Families.RecursiveWalkData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Read the checked raw and selected walked field at the same fitting
prefix of the full constructor telescope. The local-depth permutation
can be chosen independently of the values in that prefix. -/
theorem OpensWith.fieldWalkValue {ann Γ p t z vars domains}
    (opening : Opens ann Γ true p t vars domains z)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    (formed : FormedAt m.M φ n emptyWorld ConLeche.σ₀ t)
    (shared : SharedLocals m.M φ n emptyWorld ConLeche.σ₀ (vars.take p))
    (idx : Nat → Nat)
    (positions : ∀ i x, vars[i]? = some x → ∃ d A, x = .fvar d A ∧ idx d = i)
    {k : Nat} {D W : Expr} (hit : domains[k]? = some D)
    {b member params depth recursiveFields field}
    (walk : FieldWalk ann Γ b member params depth recursiveFields field D W)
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
    | recursive terminal cursor args domains indices view target result marked =>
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

end VLean.Core.Families
