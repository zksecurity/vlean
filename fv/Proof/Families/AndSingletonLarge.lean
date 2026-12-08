import Proof.Families.IndexedFrame
import Proof.Families.IndexedSyntax
import Proof.Families.SingletonNamedReplay
import Proof.Families.MutualConstructorFields
import Proof.CoreSoundness.LegacyInversion

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- A local whose type is `Prop` itself has a proof-valued type. -/
private theorem propLocalSort {Γ : Context} {d : Nat} {l : Level}
    (typed : HasSort Γ (.fvar d (.sort .zero)) l) : l = .zero := by
  obtain ⟨a, checked, sorts⟩ := typed
  cases checked with
  | step inputs rule premises =>
    cases rule with
    | core row =>
      cases row with
      | base row =>
        cases row with
        | check_fvar _ _ output =>
          rcases sorts with eq | red
          · cases Expr.sort.inj eq; rfl
          · exact False.elim (VLean.Core.Examples.Inversion.noSort red)

private theorem getElem?_exists {α : Type _} : ∀ (xs : List α) (i : Nat),
    i < xs.length → ∃ x, xs[i]? = some x
  | [], i, h => by cases i <;> simp at h
  | x :: xs, 0, _ => ⟨x, rfl⟩
  | x :: xs, i + 1, h => by
    have hi : i < xs.length := by simpa using h
    obtain ⟨y, hy⟩ := getElem?_exists xs i hi
    exact ⟨y, by simpa using hy⟩

/-- The `visible` half of a genuine indexed field certificate forces its
flag when every opened field domain is a proposition local. -/
theorem IndexedFieldSorts.twoPropDomainsErasable
    {ΓF : Context} {fields domains resultIndices : List Expr}
    {blockLevel : Level} {sorts : List Level} {erased : Bool}
    (certificate : IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erased)
    (domainCount : domains.length = fields.length)
    (domainsProp : ∀ (i : Nat) (d : Expr), domains[i]? = some d →
      ∃ depth, d = Expr.fvar depth (.sort .zero)) :
    erased = true := by
  apply certificate.visible.mpr
  intro i x l fieldAt sortAt
  have iFields : i < fields.length := (List.getElem?_eq_some_iff.mp fieldAt).1
  have iDomains : i < domains.length := by simpa [domainCount] using iFields
  obtain ⟨d, domainAt⟩ := getElem?_exists domains i iDomains
  obtain ⟨depth, domainEq⟩ := domainsProp i d domainAt
  have typed := (certificate.formed i d l domainAt sortAt).1
  rw [domainEq] at typed
  have levelZero := propLocalSort typed
  left
  simp [levelZero, Level.isZero]

/-- With the exact one-constructor erasure vector, the checked elimination
choice makes the block large as soon as its sole flag is true. -/
theorem IndexedElimination.singletonLargeOfErased
    {b : Block} {m : Member} {blockLevel : Level} {erasure : List Bool}
    (choice : IndexedElimination b m blockLevel erasure)
    (one : m.ctors.length = 1) (erasureCount : erasure.length = 1)
    (flag : erasure[0]? = some true) : b.large = true := by
  have vector : erasure = [true] := by
    obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp erasureCount
    have atZero : erasure[0]? = some x := by simp [eq]
    have xTrue : x = true := Option.some.inj (atZero.symm.trans flag)
    rw [eq, xTrue]
  rw [choice.large, one, vector]
  simp


/-- The part of an indexed constructor row needed to identify all its field
sorts as `Prop`. -/
def PropDomainEvidence {ann : Nat → Option Nat} {ΓF ΓR : Context}
    {b : Block} {m : Member} {c : Constructor} {params prefixVars : List Expr}
    {motive minor : Expr} {blockLevel : Level} {erased : Bool}
    (cert : IndexedConstructor ann ΓF ΓR b m c params prefixVars motive minor blockLevel erased) : Prop :=
  ∃ shifted fields paramDomains domains resultIndices minorDepth minorType sorts,
    IndexedConstructorOpening ann ΓF b m c params fields prefixVars paramDomains domains resultIndices shifted ∧
    IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erased ∧
    IndexedMinor fields prefixVars resultIndices motive minor
      (apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields))
      minorDepth minorType c.rhs ∧
    IndexedEquation ΓR (b.numUniverses+b.large.toNat) prefixVars fields resultIndices
      (.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0))
      (apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields)) c.rhs ∧
    ∀ (i : Nat) (d : Expr), domains[i]? = some d →
      ∃ depth, d = Expr.fvar depth (.sort .zero)

/-- For the genuine indexed member certificate, a singleton And row with
proposition-local field domains is large. The erasure-vector length comes
from the source family certificate itself. -/
theorem IndexedMember.singletonPropFieldsLarge {roles ann Γ b m c}
    (family : IndexedMember roles ann Γ b m) (one : m.ctors = [c])
    (propDomains : ∀ {params prefixVars : List Expr} {motive minor : Expr}
      {blockLevel : Level} {flag : Bool}
      (_cert : IndexedConstructor ann (withTypes Γ b roles b.formers)
        (withTypes Γ b roles b.entries) b m c params prefixVars motive minor blockLevel flag),
      PropDomainEvidence _cert) : b.large = true := by
  obtain ⟨result, blockLevel, params, indices, paramDomains, indexDomains, minors,
    motiveDepth, majorDepth, shifted, terminal, motiveType, erasure, former, choice,
    minorCount, erasureCount, rows, recursor⟩ := family.shape
  have ctorCount : m.ctors.length = 1 := by rw [one]; rfl
  have erasureCountOne : erasure.length = 1 := erasureCount.trans ctorCount
  obtain ⟨minor, hm⟩ := getElem?_exists minors 0 (by rw [minorCount, ctorCount]; omega)
  obtain ⟨flag, hf⟩ := getElem?_exists erasure 0 (by rw [erasureCountOne]; omega)
  have ctorAt : m.ctors[0]? = some c := by simp [one]
  let motive := Expr.fvar motiveDepth motiveType
  let prefixVars := params ++ motive :: minors
  have cert := rows 0 c minor flag ctorAt hm hf
  obtain ⟨shiftedCtor, fields, paramDomainsCtor, fieldDomains, resultIndices, depth, minorType, sorts,
    opening, sortCheck, minorShape, equation, domainsProp⟩ := propDomains cert
  have domainCount : fieldDomains.length = fields.length := by
    have count := opening.telescope.domainCount
    simp only [List.length_append, opening.paramCount] at count
    omega
  have flagTrue : flag = true := sortCheck.twoPropDomainsErasable domainCount domainsProp
  have flagAt : erasure[0]? = some true := by rw [← flagTrue]; exact hf
  exact choice.singletonLargeOfErased ctorCount erasureCountOne flagAt

/-- The preceding result applies to the actual frame extracted from the
member certificate, whose erasure vector has the checked constructor count. -/
theorem IndexedMember.frameLarge {roles ann Γ b m c}
    (family : IndexedMember roles ann Γ b m) (one : m.ctors = [c])
    (propDomains : ∀ {params prefixVars : List Expr} {motive minor : Expr}
      {blockLevel : Level} {flag : Bool}
      (_cert : IndexedConstructor ann (withTypes Γ b roles b.formers)
        (withTypes Γ b roles b.entries) b m c params prefixVars motive minor blockLevel flag),
      PropDomainEvidence _cert) : ∃ frame : IndexedFrame roles ann Γ b m, b.large = true := by
  obtain ⟨frame⟩ := family.frame
  exact ⟨frame, family.singletonPropFieldsLarge one propDomains⟩

end VLean.Core.Families
