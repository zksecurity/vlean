import Spec.AdmissionSoundness.ModelledPrefix

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

-- Transport earlier family facts across an installation. In particular a
-- conditional RecItem or eta law cannot start matching a newly added name.
theorem preserveAgreements {src : Environment} {ds : RecursorRows.Declarations}
    {names : Names} {E F : ConLeche.Env} (a : Recursive.Agreements src ds names E)
    (scope : PublicationScope src ds fun c => (E.find? (names.constant c)).isSome = true)
    (kept : ∀ c, (E.find? (names.constant c)).isSome = true → F.find? (names.constant c) = E.find? (names.constant c))
    (tables : ∀ c, (E.find? (names.constant c)).isSome = true → F.findTable? (names.constant c) = E.findTable? (names.constant c)) :
    Recursive.Agreements src ds names F := by
  refine ⟨{ a.environment with typeLookup := ?_, definitionLookup := ?_ },⟨?_⟩,?_,⟨?_⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_⟩,?_,a.quotientLift,a.quotientInd⟩
  · intro c n q t h
    rw [kept _ (scope.constType _ _ _ _ h)]
    exact a.environment.typeLookup c n q t h
  · intro c n q t v h hv elig
    rw [kept _ (scope.constType _ _ _ _ h)]
    exact a.environment.definitionLookup c n q t v h hv elig
  · intro c k p f q recFlag h link ctor
    rw [tables _ (scope.indData _ _ _ _ _ h)]
    exact a.projection.tableLookup c k p f q recFlag h link ctor
  · intro c k p f q rf link h ctor tbl cv n m T ht hc
    rw [tables _ (scope.indData _ _ _ _ _ h)] at ht
    rw [kept _ (scope.ctorData _ _ _ _ ctor)] at hc
    exact a.projectionBodies c k p f q rf link h ctor tbl cv n m T ht hc
  · intro c np h cv caps hit
    exact a.structureEta.etaFlag c np h cv caps (kept _ (scope.indData _ _ _ _ _ h) ▸ hit)
  · intro r p i q role h
    rw [kept _ (scope.recData _ _ _ _ h)]
    exact a.recursor.recLookup r p i q role h
  · intro k c j p f q role link h
    rw [kept _ (scope.ctorData _ _ _ _ h)]
    exact a.recursor.ctorLookup k c j p f q role link h
  · intro k c j link
    rw [kept _ (scope.ctorOf _ _ _ link).2]
    exact a.recursor.familyLookup k c j link
  · intro r j f k rhs cv mi rp ik rs item hit
    obtain ⟨rl,first,fields,body,levels⟩ := a.recursor.itemLookup r j f k rhs cv mi rp ik rs item
      (kept _ (scope.recItem _ _ _ _ _ item).1 ▸ hit)
    refine ⟨rl,first,fields,body,?_⟩
    intro c ord cc np nf ct caps link hc ht
    exact levels c ord cc np nf ct caps link (kept _ (scope.ctorOf _ _ _ link).1 ▸ hc)
      (kept _ (scope.ctorOf _ _ _ link).2 ▸ ht)
  · intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl rec item link ctor hr hc
    exact a.recursorDomain.domain r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl rec item link ctor
      (kept _ (scope.recData _ _ _ _ rec) ▸ hr) (kept _ (scope.ctorData _ _ _ _ ctor) ▸ hc)
  · intro r p i q np rec flag cv ik rs hit
    exact a.recursorK r p i q np rec flag cv ik rs (kept _ (scope.recData _ _ _ _ rec) ▸ hit)

end VLean.AdmissionSoundness
