import Proof.Families.NestedRelaxedGate
import Proof.Families.NestedRelaxedPure

/-!
# The finite validator of the full relaxed certificate

`relaxedGateB` decides every field of `RelaxedCertificate` over a witness: the raw geometry
(`NestedRelaxedGeometry`), the pure fields (`NestedRelaxedPure`), the stage fields, the root and
seeds with their row gate, and the generated family and stream (`NestedRelaxedGate`). The soundness
theorem `relaxedGate_sound` concludes exactly `RelaxedCertificate … w (p.published before roles)`.

The premises are positive and explicit: the literal entries and the `HeadSupport` of the five stage
bundles (from the sources), the freshness of the block's slots and the constructor data of the
auxiliary rules' families (from the preceding context), and the four computed equalities of the
witness (class reading, generator, classes, tables), each by construction of the witness.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedValidator
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedRelaxedGeometry VLean.FamilySoundness.NestedRelaxedPure
  VLean.FamilySoundness.NestedRelaxedGate VLean.FamilySoundness.NestedDecodeView

section Validator
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (annotations : Nat → Option Nat)
  (p : PublicBlock) (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg)
  (cd : Nat → Nat → Nat → Bool)

/-- **The gate**: every field of the relaxed certificate, decided. -/
def relaxedGateB : Bool :=
  [structureB p, indexNodupB p, namesB p, originalNamesB p, auxNamesB p, boundsB p,
    formerTelescopesB p, recursiveFlagB p, ctorHeadsB p, originalMajorsB p, auxRulesB p groups cd,
    ruleKeysB p, formersTypedB p src w G, formersSortB p w, parametersB p w, openedB p w,
    indicesB roles p src w G, ctorsB roles p src w G, classScopesB p w, classCountB w,
    classesB roles p src w G, memberClassesB p w, rootSitesB p src w G, rootB roles p src w G,
    seedsB roles p src w G, nestedClassB p w, largeAllowedB p w, slotsB w, kindsB w, minorsB w,
    recordsB p w, generatedLengthsB p w, streamTypedB roles p src w G, generatedTypesB roles p src w G,
    generatedRulesB roles p src w G, recursorKB p w, ruleShapesB p w, majorsFireB p w, ruleBindersB p w,
    streamTypesB roles p src w G, streamRulesB roles p src w G, projectionsB p src w G,
    iotaB p src w G annotations].all id

/-- **The gate is sound to the full relaxed certificate.** -/
theorem relaxedGate_sound
    (E : Entries before.1 G)
    (headsB : HeadSupport (beforeBundle src p).stage (beforeBundle src p).view)
    (headsF : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (headsR : HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view)
    (headsC : HeadSupport (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view)
    (headsU : HeadSupport (rulesBundle roles src p w).stage (rulesBundle roles src p w).view)
    (fresh : ∀ c ∈ p.constants, before.1.slotPrivate c.index = false ∧
      ∀ u t q, ¬before.1.constType c.index u t q)
    (hcd : ∀ i np nf, cd i np nf = true → ∃ q, before.2.ctorData i np nf q)
    (hread : ConLeche.classRead (shape p w.sort).nP
      (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)) (shape p w.sort).recs =
        some w.read)
    (hgen : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read w.data =
      some w.gen)
    (hcls : w.classes = w.gen.cls)
    (htab : ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables)
    (h : relaxedGateB roles annotations p src w G cd = true) :
    RelaxedCertificate roles annotations groups before p src w (p.published before roles) := by
  have hall := List.all_eq_true.mp h
  have g1 := hall (structureB p) (by simp)
  have g2 := hall (indexNodupB p) (by simp)
  have g3 := hall (namesB p) (by simp)
  have g4 := hall (originalNamesB p) (by simp)
  have g5 := hall (auxNamesB p) (by simp)
  have g6 := hall (boundsB p) (by simp)
  have g7 := hall (formerTelescopesB p) (by simp)
  have g8 := hall (recursiveFlagB p) (by simp)
  have g9 := hall (ctorHeadsB p) (by simp)
  have g10 := hall (originalMajorsB p) (by simp)
  have g11 := hall (auxRulesB p groups cd) (by simp)
  have g12 := hall (ruleKeysB p) (by simp)
  have g13 := hall (formersTypedB p src w G) (by simp)
  have g14 := hall (formersSortB p w) (by simp)
  have g15 := hall (parametersB p w) (by simp)
  have g16 := hall (openedB p w) (by simp)
  have g17 := hall (indicesB roles p src w G) (by simp)
  have g18 := hall (ctorsB roles p src w G) (by simp)
  have g19 := hall (classScopesB p w) (by simp)
  have g20 := hall (classCountB w) (by simp)
  have g21 := hall (classesB roles p src w G) (by simp)
  have g22 := hall (memberClassesB p w) (by simp)
  have g23 := hall (rootSitesB p src w G) (by simp)
  have g24 := hall (rootB roles p src w G) (by simp)
  have g25 := hall (seedsB roles p src w G) (by simp)
  have g26 := hall (nestedClassB p w) (by simp)
  have g27 := hall (largeAllowedB p w) (by simp)
  have g28 := hall (slotsB w) (by simp)
  have g29 := hall (kindsB w) (by simp)
  have g30 := hall (minorsB w) (by simp)
  have g31 := hall (recordsB p w) (by simp)
  have g32 := hall (generatedLengthsB p w) (by simp)
  have g33 := hall (streamTypedB roles p src w G) (by simp)
  have g34 := hall (generatedTypesB roles p src w G) (by simp)
  have g35 := hall (generatedRulesB roles p src w G) (by simp)
  have g36 := hall (recursorKB p w) (by simp)
  have g37 := hall (ruleShapesB p w) (by simp)
  have g38 := hall (majorsFireB p w) (by simp)
  have g39 := hall (ruleBindersB p w) (by simp)
  have g40 := hall (streamTypesB roles p src w G) (by simp)
  have g41 := hall (streamRulesB roles p src w G) (by simp)
  have g42 := hall (projectionsB p src w G) (by simp)
  have g43 := hall (iotaB p src w G annotations) (by simp)
  obtain ⟨originals, nested⟩ := structureB_sound g1
  exact
  { originals := originals
    nested := nested
    fresh := ⟨by simpa [indexNodupB] using g2, fresh⟩
    names := by simpa [namesB] using g3
    originalNames := originalNamesB_sound g4
    auxNames := auxNamesB_sound g5
    bounds := boundsB_sound g6
    formerTelescopes := formerTelescopesB_sound g7
    recursiveFlag := recursiveFlagB_sound g8
    ctorHeads := ctorHeadsB_sound g9
    originalMajors := originalMajorsB_sound g10
    auxRules := auxRulesB_sound hcd g11
    ruleKeys := ruleKeysB_sound g12
    formersTyped := formersTypedB_sound p src w G E headsB g13
    formersSort := formersSortB_sound p w g14
    parameters := by simpa [parametersB] using g15
    opened := openedB_sound p w g16
    indices := indicesB_sound roles p src w G E headsF g17
    ctors := ctorsB_sound roles p src w G E headsF g18
    classRead := hread
    classScopes := fun key hk => by
      simpa using List.all_eq_true.mp g19 key hk
    classCount := by simpa [classCountB] using g20
    classes := classesB_sound roles p src w G E headsF g21
    memberClasses := g22
    rootSites := rootSitesB_sound p src w G g23
    root := rootB_sound roles p src w G E headsF headsR g24
    seeds := seedsB_sound roles p src w G E headsF headsR g25
    generated := hgen
    nestedClass := g26
    largeAllowed := largeAllowedB_sound p w g27
    agree := by rw [hcls]
    slots := slotsB_sound w g28
    kinds := kindsB_sound w g29
    minors := by simpa [minorsB] using g30
    records := by simpa [recordsB] using g31
    generatedLengths := by simpa [generatedLengthsB] using g32
    streamTyped := streamTypedB_sound roles p src w G E headsC g33
    generatedTypes := generatedTypesB_sound roles p src w G E headsC g34
    generatedRules := generatedRulesB_sound roles p src w G E headsU g35
    recursorK := recursorKB_sound p w g36
    ruleShapes := ruleShapesB_sound p w g37
    majorsFire := majorsFireB_sound p w g38
    ruleBinders := ruleBindersB_sound p w g39
    streamTypes := streamTypesB_sound roles p src w G E headsU g40
    streamRules := streamRulesB_sound roles p src w G E headsU g41
    tables := htab
    projections := projectionsB_sound p src w G E g42
    iota := iotaB_sound p src w G annotations g43
    publication := rfl }

end Validator

end VLean.FamilySoundness.NestedRelaxedValidator
