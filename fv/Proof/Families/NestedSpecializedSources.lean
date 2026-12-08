import Proof.Families.NestedPublicNormalizationBridge
import Proof.Families.NestedSourceAliases
import Proof.Families.NestedDefinitionHeads

/-!
# The specialized definition lookups of the source view

`SpecializedDefs r view env'` (`NestedPublicNormalizationBridge`) is the proof-side relation that makes a
public definition path a target chain: each stored definition of the authenticated view is found at the
renamed name, at the same level arity, with every correctly sized specialization of the target's body the
renaming of the view's, and a target name that is not a `Nat` operation. This module instantiates it:

* `sources_specializedDefs`: for the source table's own environment `src.environment`, against an
  environment agreed with the source's names. A definition entry is read by
  `NestedSourceDefinitions.definition_specializes` (any arity); an alias entry (arity zero) by the
  same-provider definition and type lookups of the agreement. Type-only, former and constructor entries
  record no definition.
* `sources_specializedDefs_history`: the `¬ NatOpName` guard from
  `NestedDefinitionHeads.source_valueHeadSafe`, at the history naming.
* `specializedDefs_keeps`: the relation transports to any target environment that keeps the old one's
  lookups (no definition is added by a later stage).
* `specializedDefs_extendView`: and through `extendView`, whose new entries are theorems and so cannot
  supply a definition lookup.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSpecializedSources
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
  VLean.CoreSoundness VLean.FamilySoundness.NestedPublicNormalizationBridge
  VLean.FamilySoundness.NestedSourcesBridge VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedDefinitionNormalization VLean.Families.NestedLiteralWhnf
open VLean.TermAdmission (historyNames)

/-- **The source table's definitions have specialized target lookups.** The guard that the renamed
names are no `Nat` operations is a hypothesis here, discharged at the history in
`sources_specializedDefs_history`. -/
theorem sources_specializedDefs {before : Context} {groups : List SourceGroup}
    (src : Sources before groups) {n : Names} {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 n env) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i)
    (safe : ∀ (N : ConLeche.Name) (cv : ConLeche.ConstantVal) (v : ConLeche.Expr)
      (hint : ConLeche.ReducibilityHint),
      src.environment.find? N = some (.defnInfo cv v hint) → ¬ NatOpName (r N)) :
    SpecializedDefs r src.environment env := by
  intro C cv value hint found
  obtain ⟨entry, he, same, named⟩ := env_find_entry src found
  have notOp := safe C cv value hint found
  cases entry with
  | typeOnly => simp [SourceEntry.record] at same
  | former => simp [SourceEntry.record] at same
  | ctor => simp [SourceEntry.record] at same
  | alias i target u =>
    simp only [SourceEntry.record, ConLeche.ConstantInfo.defnInfo.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    obtain ⟨_, _, kind, prim, elim, q, typed, valueFact⟩ := src.valid _ he
    obtain ⟨cv', hint', hit⟩ := agree.definitionLookup i 0 q (.sort u) (.const target []) typed valueFact
      (.inl ⟨prim, elim⟩)
    obtain ⟨ci, hitTy, arity, nd, ty⟩ := agree.typeLookup i 0 q (.sort u) typed
    have ciEq := Option.some.inj (hitTy.symm.trans hit)
    subst ci
    have nilParams : cv'.levelParams = [] := List.length_eq_zero_iff.mp arity
    have named' : C = indexNames.constant i := named
    subst named'
    refine ⟨cv', _, hint', by rw [hr i]; exact hit, ?_, ?_, notOp⟩
    · simp [SourceEntry.value, SourceEntry.arity, formals, nilParams]
    · intro us hus
      have hus0 : us = [] := List.length_eq_zero_iff.mp (by simpa [SourceEntry.value, SourceEntry.arity,
        formals] using hus)
      subst hus0
      rw [nilParams]
      simp [SourceEntry.value, term, declarationNames, renameExpr, hr target, ConLeche.Expr.instantiateLevelParams]
  | definition i arity type body =>
    simp only [SourceEntry.record, ConLeche.ConstantInfo.defnInfo.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    obtain ⟨cv', value', hint', hit, hlen, hval⟩ :=
      VLean.FamilySoundness.NestedSourceDefinitions.definition_specializes src agree he r hr
    have named' : C = indexNames.constant i := named
    subst named'
    refine ⟨cv', value', hint', hit, ?_, ?_, notOp⟩
    · simp [SourceEntry.value, SourceEntry.arity, formals, hlen]
    · intro us hus
      have hus' : us.length = arity := by simpa [SourceEntry.value, SourceEntry.arity, formals] using hus
      simpa [SourceEntry.value, SourceEntry.arity, formals] using hval us hus'

/-- **At the history naming**, the guard from `source_valueHeadSafe`. -/
theorem sources_specializedDefs_history {xs prior : List VLean.Core.Admission.Declaration}
    {Γ₀ before : Context} {groups : List SourceGroup}
    (full : VLean.Core.Admission.Admits xs Γ₀) (suffix : prior <:+ xs)
    (previous : VLean.Core.Admission.Admits prior before) (src : Sources before groups)
    (base : ConLeche.Env) {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 (historyNames xs (base.consts.map (·.name))) env)
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (historyNames xs (base.consts.map (·.name))).constant i) :
    SpecializedDefs r src.environment env :=
  sources_specializedDefs src agree r hr (fun _ _ _ _ found =>
    (VLean.FamilySoundness.NestedDefinitionHeads.source_valueHeadSafe full suffix previous src base r hr
      found).1)

/-- **The relation transports to a target that keeps the old lookups.** -/
theorem specializedDefs_keeps {r : ConLeche.Name → ConLeche.Name} {view env env' : ConLeche.Env}
    (h : SpecializedDefs r view env)
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci) :
    SpecializedDefs r view env' := by
  intro C cv value hint found
  obtain ⟨cv', value', hint', hit, hlen, hval, notOp⟩ := h C cv value hint found
  exact ⟨cv', value', hint', keep _ _ hit, hlen, hval, notOp⟩

/-- **A view extended by typed (theorem) entries has the same definition lookups.** -/
theorem extendView_find_defn {view : ConLeche.Env} {ps : List ConLeche.Name} {cs : List Constant}
    {N : ConLeche.Name} {cv : ConLeche.ConstantVal} {v : ConLeche.Expr}
    {hint : ConLeche.ReducibilityHint}
    (h : (extendView view ps cs).find? N = some (.defnInfo cv v hint)) :
    view.find? N = some (.defnInfo cv v hint) := by
  change (view.consts ++ cs.map (typedEntry ps)).find? (fun x => x.name == N) = some _ at h
  rw [List.find?_append] at h
  cases old : view.consts.find? (fun x => x.name == N) with
  | some oldci =>
    rw [old] at h
    have same : oldci = .defnInfo cv v hint := Option.some.inj h
    subst same
    exact old
  | none =>
    rw [old] at h
    simp only [Option.none_or] at h
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨c, _, hc⟩ := List.mem_map.mp mem
    simp [typedEntry] at hc

theorem specializedDefs_extendView {r : ConLeche.Name → ConLeche.Name} {view env' : ConLeche.Env}
    {ps : List ConLeche.Name} {cs : List Constant} (h : SpecializedDefs r view env') :
    SpecializedDefs r (extendView view ps cs) env' :=
  fun C cv value hint found => h C cv value hint (extendView_find_defn found)

end VLean.FamilySoundness.NestedSpecializedSources
