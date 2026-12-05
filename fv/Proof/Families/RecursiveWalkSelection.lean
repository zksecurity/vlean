import Proof.Families.RecursiveWalkData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

theorem RecursiveOpening.domainLength {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) :
    opening.fieldDomains.length = ctor.numFields := by
  obtain ⟨_,_,_,_,_,fold⟩ := opening.walkedCertificate
  exact fold.domainLength.trans opening.fieldCount

theorem RecursiveOpening.walkedLength {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) :
    opening.walkedDomains.length = ctor.numFields := by
  obtain ⟨_,_,_,_,_,fold⟩ := opening.walkedCertificate
  exact fold.walkedLength.1.trans opening.fieldCount

/-- Choose exactly the walk recorded at this constructor field. The
choice affects only the proof-side support recipe. -/
theorem RecursiveOpening.selectWalkExists {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) (i : Nat) (bound : i < ctor.numFields) :
    Nonempty (FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields
      (opening.fields.getD i (.sort .zero)) (opening.fieldDomains.getD i (.sort .zero))
      (opening.walkedDomains.getD i (.sort .zero))) := by
  obtain ⟨_,_,_,_,_,fold⟩ := opening.walkedCertificate
  have fieldAt := List.getElem?_eq_getElem (show i < opening.fields.length by rwa [opening.fieldCount])
  have domainAt := List.getElem?_eq_getElem (show i < opening.fieldDomains.length by rwa [opening.domainLength])
  have walkedAt := List.getElem?_eq_getElem (show i < opening.walkedDomains.length by rwa [opening.walkedLength])
  have recorded := fold.fieldWalkAt i _ _ _ fieldAt domainAt walkedAt
  simpa only [List.getD_eq_getElem?_getD,fieldAt,domainAt,walkedAt,Option.getD_some] using recorded

noncomputable def RecursiveOpening.selectWalk {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) (i : Nat) (bound : i < ctor.numFields) :
    FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields
      (opening.fields.getD i (.sort .zero)) (opening.fieldDomains.getD i (.sort .zero))
      (opening.walkedDomains.getD i (.sort .zero)) := Classical.choice (opening.selectWalkExists i bound)

/-- Argument binders are opened beyond both the current constructor
prefix and every free local in the selected walked expression. -/
def RecursiveOpening.argumentBase {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) (i : Nat) : Nat :=
  max (params.length+1+i) (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero))).fvarRange

noncomputable def RecursiveOpening.selectedBound {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w i : Nat) : (Nat → V) → V :=
  if bound : i < ctor.numFields then
    (opening.selectWalk i bound).support M φ w (opening.argumentBase i)
      (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
  else fun _ => empty

theorem RecursiveOpening.selectedBoundInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w i : Nat) :
    InvOnF (RecursiveBoundLevels params.length 1
      (ordinaryField opening.fields opening.recursiveFields) i) (opening.selectedBound M φ w i) := by
  unfold RecursiveOpening.selectedBound
  split
  next bound =>
    have hit : opening.walkedDomains[i]? = some (opening.walkedDomains.getD i (.sort .zero)) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.walkedLength])]
      rfl
    exact FieldWalk.supportInvariant opening injective hit (opening.selectWalk i bound) _ (Nat.le_max_left _ _) M φ w
  next => exact InvOnF.const _ _

theorem RecursiveOpening.selectedDomainInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (i : Nat)
    (ordinary : ordinaryField opening.fields opening.recursiveFields i = true) :
    InvOnF (RecursiveBoundLevels params.length 1
      (ordinaryField opening.fields opening.recursiveFields) i)
      (evalF M φ (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))) := by
  cases atIndex : opening.walkedDomains[i]? with
  | some W =>
    rw [List.getD_eq_getElem?_getD,atIndex]
    exact opening.ordinaryInvariant injective atIndex ordinary M φ
  | none =>
    rw [List.getD_eq_getElem?_getD,atIndex]
    exact InvOnF.const _ _

end VLean.Core.Families
