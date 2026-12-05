import Proof.Families.RecursiveWalkValue
import Proof.Families.RecursiveWalkKinds
import Proof.Families.RecursiveArgumentBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

/-- The selected interpretation of one field in the constructor fold.
The recursive case retains its target and the local marked recursive. -/
inductive FieldWalk (ann : Nat → Option Nat) (Γ : Context) (b : Block) (m : Member)
    (params : List Expr) (depth : Nat) (recursiveFields : List Expr) (field : Expr) : Expr → Expr → Type
  | plain (domain : Expr) (absent : Occurs domain [recursiveFamily b m] false) :
      FieldWalk ann Γ b m params depth recursiveFields field domain domain
  | erased (domain terminal cursor : Expr) (args domains : List Expr)
      (view : RecursiveFieldView ann Γ b m params depth domain terminal args domains cursor)
      (absent : Occurs terminal [recursiveFamily b m] false) :
      FieldWalk ann Γ b m params depth recursiveFields field domain (closeArguments args domains terminal)
  | recursive (domain terminal cursor : Expr) (args domains indices : List Expr)
      (view : RecursiveFieldView ann Γ b m params depth domain terminal args domains cursor)
      (target : terminal = apps (recursiveFamily b m) (params ++ indices))
      (result : IndApp terminal [recursiveFamily b m] 0 (universes b.numUniverses b.large.toNat) params m.numIndices)
      (marked : field ∈ recursiveFields) :
      FieldWalk ann Γ b m params depth recursiveFields field domain (closeArguments args domains terminal)

def FieldWalk.widen {ann Γ b m params depth recursiveFields field domain walked}
    (walk : FieldWalk ann Γ b m params depth recursiveFields field domain walked)
    {more : List Expr} (included : ∀ x ∈ recursiveFields, x ∈ more) :
    FieldWalk ann Γ b m params depth more field domain walked := by
  cases walk with
  | plain absent => exact .plain domain absent
  | erased terminal cursor args domains view absent => exact .erased domain terminal cursor args domains view absent
  | recursive terminal cursor args domains indices view target result marked =>
    exact .recursive domain terminal cursor args domains indices view target result (included _ marked)

private theorem getSnoc {α : Type _} {xs : List α} {last x : α} {i : Nat}
    (hit : (xs ++ [last])[i]? = some x) :
    (i < xs.length ∧ xs[i]? = some x) ∨ (i = xs.length ∧ x = last) := by
  by_cases earlier : i < xs.length
  · exact Or.inl ⟨earlier,by rwa [List.getElem?_append_left earlier] at hit⟩
  · have valid := (List.getElem?_eq_some_iff.mp hit).1
    have atEnd : i = xs.length := by simp only [List.length_append,List.length_singleton] at valid; omega
    subst i
    exact Or.inr ⟨rfl,by simpa using hit.symm⟩

theorem RecursiveFields.domainLength {ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit) :
    domains.length = fields.length := by
  induction fold <;> simp_all

/-- Every actual constructor field has exactly the walk recorded by the
fold, with the original field/domain/walked positions kept aligned. -/
theorem RecursiveFields.fieldWalkAt {ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit) :
    ∀ (i : Nat) (x D W : Expr), fields[i]? = some x → domains[i]? = some D → walked[i]? = some W →
      Nonempty (FieldWalk ann Γ b m params depth recursiveFields x D W) := by
  induction fold with
  | nil => simp
  | plain =>
    rename_i fs ds hs cs ws rs x domain bit prev absent ih
    intro i y D W fieldAt domainAt walkedAt
    rcases getSnoc fieldAt with ⟨lt,fieldAt⟩ | ⟨rfl,rfl⟩
    · exact ih i y D W fieldAt
        (by rwa [List.getElem?_append_left (prev.domainLength ▸ lt)] at domainAt)
        (by rwa [List.getElem?_append_left (prev.walkedLength.1 ▸ lt)] at walkedAt)
    · have eqD : D = domain := by simpa [prev.domainLength] using domainAt.symm
      have eqW : W = domain := by simpa [prev.walkedLength.1] using walkedAt.symm
      subst D; subst W
      exact ⟨.plain domain absent⟩
  | erased =>
    rename_i fs ds hs cs ws rs args argumentDomains x domain terminal cursor bit prev view absent ih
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
  | recursive =>
    rename_i fs ds hs cs ws rs args argumentDomains indices x domain terminal cursor hypType call hypDepth bit prev view target result hyp recur ih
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
      exact ⟨.recursive domain terminal cursor args argumentDomains indices view target result
        (List.mem_append_right _ List.mem_cons_self)⟩

/-- Each selected interpretation preserves its raw field's value at a
formed valuation. No equality is asserted for invalid prefixes. -/
theorem FieldWalk.value {ann Γ b member params depth recursiveFields field domain walked}
    (walk : FieldWalk ann Γ b member params depth recursiveFields field domain walked)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ domain) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
      eval m.M φ σ ConLeche.ρ₀ (term n w.index walked) := by
  cases walk with
  | plain => rfl
  | erased terminal cursor args domains view absent => exact view.walkedValue m ag formed
  | recursive terminal cursor args domains indices view target result marked => exact view.walkedValue m ag formed

/-- Ordinary fields need no recursive support; a recursive function field
uses its actual walked Pi spine to glue supports over the arguments. -/
noncomputable def FieldWalk.support {ann Γ b member params depth recursiveFields field domain walked}
    (walk : FieldWalk ann Γ b member params depth recursiveFields field domain walked)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w base : Nat) (selected : ConLeche.Expr) : (Nat → V) → V := by
  cases walk with
  | plain => exact fun _ => ConLeche.SetTheory.empty
  | erased => exact fun _ => ConLeche.SetTheory.empty
  | recursive terminal cursor args domains indices view target result marked =>
    exact recursiveSpineBound M φ w base args.length selected

/-- The selected support recipe meets the producer's global bound
invariance condition directly from the recursive certificate. -/
theorem FieldWalk.supportInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (nameInjective : Function.Injective names.constant) {i : Nat} {field domain walked : Expr}
    (hit : opening.walkedDomains[i]? = some walked) {depth : Nat}
    (walk : FieldWalk opening.annotation Γ b member params depth opening.recursiveFields field domain walked)
    (base : Nat) (later : params.length+1+i ≤ base)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) :
    InvOnF (RecursiveBoundLevels params.length 1
      (ordinaryField opening.fields opening.recursiveFields) i)
      (walk.support M φ w base (opening.walkedTerm walked)) := by
  cases walk with
  | plain => exact InvOnF.const _ _
  | erased => exact InvOnF.const _ _
  | recursive terminal cursor args domains indices view target result marked =>
    exact opening.argumentBoundInvariant nameInjective hit
      (view.opens.walkedArgumentDomains view.independentDomains) base later M φ w

end VLean.Core.Families
