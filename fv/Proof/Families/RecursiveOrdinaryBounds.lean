import Proof.Families.RecursiveWalkKinds
import Proof.Families.RecursiveInvariance
import Proof.Families.Crest
import Proof.Families.FieldValues

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The constructor opening records consecutive positions before the
member-hole slots are inserted. -/
theorem FieldOpeningAt.fieldPosition {n idx params fields domains body}
    (opening : FieldOpeningAt n idx params fields domains body) {i : Nat} {x : Expr}
    (hit : fields[i]? = some x) :
    ∃ d A, x = .fvar d A ∧ idx d = params.length+i := by
  have atAll : (params ++ fields)[params.length+i]? = some x := by
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  have placed := opening.1 (params.length+i) x atAll
  cases x <;> simp only [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars] at placed
  all_goals try contradiction
  case fvar d A =>
    exact ⟨d,A,rfl,(ConLeche.Expr.fvar.inj placed).1⟩

/-- Every variable in the combined parameter-and-field spine has its
recorded consecutive index. -/
theorem FieldOpeningAt.position {n idx params fields domains body}
    (opening : FieldOpeningAt n idx params fields domains body) {i : Nat} {x : Expr}
    (hit : (params ++ fields)[i]? = some x) :
    ∃ d A, x = .fvar d A ∧ idx d = i := by
  have placed := opening.1 i x hit
  cases x <;> simp only [term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars] at placed
  all_goals try contradiction
  case fvar d A => exact ⟨d,A,rfl,(ConLeche.Expr.fvar.inj placed).1⟩

/-- The selected walked term in the canonical member-hole frame. -/
def RecursiveOpening.walkedTerm {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) (W : Expr) : ConLeche.Expr :=
  ((term (declarationNames names b.recFormals)
      (recursiveDepth params.length 1 opening.depths) W).eraseFVarTys).replaceApps
    (ConLeche.nestCanonSub [names.constant member.former.index]
      ((familyFormals b.numUniverses).map ConLeche.Level.param) params.length) 0 params.length

/-- An ordinary walked field reads no member hole and no earlier
recursive field. This supplies the producer's domain-invariance premise
for both plain fields and fields whose recursive occurrence is erased. -/
theorem RecursiveOpening.ordinaryInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (nameInjective : Function.Injective names.constant) {i : Nat} {W : Expr}
    (hit : opening.walkedDomains[i]? = some W)
    (ordinary : ordinaryField opening.fields opening.recursiveFields i = true)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    InvOnF (RecursiveBoundLevels params.length 1
      (ordinaryField opening.fields opening.recursiveFields) i)
      (evalF M φ (opening.walkedTerm W)) := by
  obtain ⟨motive,recApp,hyps,calls,bit,fold⟩ := opening.walkedCertificate
  have valid : i < opening.fields.length := by
    rw [← fold.walkedLength.1]
    exact (List.getElem?_eq_some_iff.mp hit).1
  let x := opening.fields[i]
  have atField : opening.fields[i]? = some x := List.getElem?_eq_getElem valid
  have notRecursive : x ∉ opening.recursiveFields := by
    simpa [ordinaryField,atField] using ordinary
  have absent := fold.ordinaryAbsent i x W atField hit notRecursive
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth params.length 1 opening.depths
  have rawClear : (term ns idx W).nestOcc [names.constant member.former.index] 0 0 = false := by
    simpa [memberNames,recursiveFamily,ns,declarationNames] using occurrenceAtRoot ns nameInjective idx absent
  have erasedClear : ((term ns idx W).eraseFVarTys).nestOcc [names.constant member.former.index] 0 0 = false :=
    (occursAfterErase _ _).trans rawClear
  have bound := opening.separated.fieldBoundInvariant ns opening.depths opening.injective params.length 1
    (fun j x h => FieldOpeningAt.fieldPosition opening.frame h) hit M φ ConLeche.ρ₀
  unfold RecursiveOpening.walkedTerm
  rw [plainDomainUnchanged _ _ _ erasedClear]
  intro σ τ agree
  change eval M φ σ ConLeche.ρ₀ (term ns idx W).eraseFVarTys =
    eval M φ τ ConLeche.ρ₀ (term ns idx W).eraseFVarTys
  rw [← eval_erasedEq σ (erasedEq_eraseFVarTys (term ns idx W)) ConLeche.ρ₀,
    ← eval_erasedEq τ (erasedEq_eraseFVarTys (term ns idx W)) ConLeche.ρ₀]
  exact bound σ τ agree

end VLean.Core.Families
