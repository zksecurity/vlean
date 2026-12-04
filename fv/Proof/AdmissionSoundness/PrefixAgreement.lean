import Spec.AdmissionSoundness.ModelledPrefix

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

/-- Only names of enabled providers enter the agreement. In particular a
fresh point record cannot activate a conditional recursor or structure law. -/
theorem growPrefixAgreements {src : Environment} {ds : RecursorRows.Declarations}
    {n : Names} {E F : ConLeche.Env}
    (ag : Recursive.Agreements src ds n E)
    (scope : PublicationScope src ds fun c => (E.find? (n.constant c)).isSome = true)
    (old : ∀ c, (E.find? (n.constant c)).isSome = true → F.find? (n.constant c) = E.find? (n.constant c))
    (tables : ∀ c, F.findTable? (n.constant c) = E.findTable? (n.constant c)) :
    Recursive.Agreements src ds n F := by
  refine ⟨{ ag.environment with typeLookup := ?_, definitionLookup := ?_ },⟨?_⟩,?_,⟨?_⟩,⟨?_,?_,?_,?_⟩,
    ⟨?_⟩,?_,ag.quotientLift,ag.quotientInd⟩
  · intro c u r t h
    rw [old c (scope.constType _ _ _ _ h)]
    exact ag.environment.typeLookup _ _ _ _ h
  · intro c u r t v ht hv cond
    rw [old c (scope.constType _ _ _ _ ht)]
    exact ag.environment.definitionLookup _ _ _ _ _ ht hv cond
  · intros
    rw [tables]
    apply ag.projection.tableLookup <;> assumption
  · intro c k p f q rf own ind ctor tbl cv a b T ht hk
    rw [tables] at ht
    rw [old k (scope.ctorOf _ _ _ own).1] at hk
    exact ag.projectionBodies _ _ _ _ _ _ own ind ctor _ _ _ _ _ ht hk
  · intro c p h cv caps hcv
    rw [old c (scope.indData _ _ _ _ _ h)] at hcv
    exact ag.structureEta.etaFlag c p h cv caps hcv
  · intro r p i q kind h
    rw [old r (scope.recData _ _ _ _ h)]
    exact ag.recursor.recLookup r p i q kind h
  · intro k c j p f q kind own ctor
    rw [old k (scope.ctorOf _ _ _ own).1]
    exact ag.recursor.ctorLookup _ _ _ _ _ _ kind own ctor
  · intro k c j own
    rw [old c (scope.ctorOf _ _ _ own).2]
    exact ag.recursor.familyLookup _ _ _ own
  · intro r j f k rhs cv mi rp ik rules item find
    rw [old r (scope.recItem _ _ _ _ _ item).1] at find
    obtain ⟨rl,hit,arity,body,comp⟩ := ag.recursor.itemLookup _ _ _ _ _ _ _ _ _ _ item find
    refine ⟨rl,hit,arity,body,?_⟩
    intro c pos cc p fields ct caps own hk hc
    rw [old k (scope.ctorOf _ _ _ own).1] at hk
    rw [old c (scope.ctorOf _ _ _ own).2] at hc
    exact comp _ _ _ _ _ _ _ own hk hc
  · intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl data item own ctor hr hk hrl
    rw [old r (scope.recData _ _ _ _ data)] at hr
    rw [old k (scope.ctorOf _ _ _ own).1] at hk
    exact ag.recursorDomain.domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      data item own ctor hr hk hrl
  · intro r p i q np rd rk cv ik rules hr
    rw [old r (scope.recData _ _ _ _ rd)] at hr
    exact ag.recursorK r p i q np rd rk cv ik rules hr


-- Every stored template binds its own level parameters. Free universe names
-- are therefore immaterial to the nine declaration agreements.
theorem prefixFormals {src : Environment} {ds : RecursorRows.Declarations}
    {n : Names} {E : ConLeche.Env} (ag : Recursive.Agreements src ds n E)
    (ps : List ConLeche.Name) : Recursive.Agreements src ds (declarationNames n ps) E :=
  ⟨⟨ag.environment.primitiveLookup, ag.environment.boolCtorLookup, ag.environment.natCtorLookup,
    ag.environment.stringLookup, ag.environment.stringHead, ag.environment.natLookup,
    ag.environment.typeLookup, ag.environment.definitionLookup⟩,
    ⟨ag.projection.tableLookup⟩, ag.projectionBodies, ⟨ag.structureEta.etaFlag⟩,
    ⟨ag.recursor.recLookup, ag.recursor.ctorLookup, ag.recursor.familyLookup, ag.recursor.itemLookup⟩,
    ⟨ag.recursorDomain.domain⟩, ag.recursorK,
    ⟨ag.quotientLift.liftLookup, ag.quotientLift.mkLookup⟩, ⟨ag.quotientInd.indLookup⟩⟩

end VLean.AdmissionSoundness
