import Proof.TermAdmission.ReservedAutoParam
import Proof.Families.NestedAnnotationReadings
import Proof.Families.NestedPublicIota
import Proof.Families.NestedSourcesBridge

/-!
# The annotation roles of the preceding history, and the `autoParam` helper's inhabited identity

`NestedPublicIota.AnnotationRoles ann r find` is the target interpretation of the preceding history's
role column: a slot of arity one is `outParam` or `semiOutParam` stored as `fun (α : Sort u) => α`, a slot of
arity two is `optParam` or `autoParam`, stored as `fun α _ => α`, the last with an inhabitant of the second
domain's type named by the domain's name followed by `missing`. This module prepares it, with no activation of
`Reserved`, `Admits` or `Covered`.

* `identityAt_keeps`: an identity reading survives later pushes (`Keeps`).
* `identityUnary_of_agreement`, `identityParameter_of_agreement`: the unary and the parameter
  identity of a slot from the environment agreement, the slot's source type, source value and eligibility
  (a published point that is neither a primitive nor an eliminator).
* `autoParam_inhabited`: the inhabited identity at the target name of `autoParam` from the raw positive
  match `autoParamMatches`, the same-provider source facts, the stored families of the prior nested
  blocks, and the history naming of the `missing` constructor. The lookup of `missing` is the stored
  constructor of the prior `Syntax` member (`GroupStored.ctor`); it survives later pushes by `Keeps`.
* `annotationRoles_of_identities`, `annotationRoles_history`: `AnnotationRoles` for `Reserved.annotations h`
  from the identity readings of the slots, the names being the history's pinned names
  (`annotation_pinned`: `historyNamesOnPrefix`, every role name being protected);
* `annotationRoles_of_slots`: the same from the source facts of the role slots at the prefix's context
  (`UnarySlot`, `ParameterSlot`: a published type and a published identity value at the slot's own arity,
  neither a primitive nor an eliminator), the environment agreement, and the `autoParam` identity;
* `annotationRoles_keeps`: the roles survive later pushes.

What is not derived here is the slot facts themselves, that is, that an authenticated `optParam`,
`outParam` or `semiOutParam` index of the prefix is a matched point of the history with a published value
and untouched columns. That needs the classification of the canonical entry (a point; a matched family block
carries no such name, by its reserved identity and its recursor name `former.rec`) and the persistence of the
slot's columns through later steps.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedAnnotationRoles
open VLean.Core VLean.Core.Admission VLean.CoreSoundness
open VLean.FamilySoundness.NestedAnnotationReadings (IdentityAt)
open VLean.FamilySoundness.NestedPublicIota (AnnotationRoles)
open VLean.Core.Families.Nested.PublicCheck (indexNames)

/-! ## The identity readings survive later pushes -/

theorem identityAt_keeps {find find' : ConLeche.Name → Option ConLeche.ConstantInfo}
    {name : ConLeche.Name} {k : Nat} (h : IdentityAt find name k)
    (keep : ∀ x ci, find x = some ci → find' x = some ci) : IdentityAt find' name k := by
  cases h with
  | unary cv p hint stored levels => exact .unary cv p hint (keep _ _ stored) levels
  | parameter cv p hint stored levels => exact .parameter cv p hint (keep _ _ stored) levels
  | inhabited cv p typeName hint stored levels witness found type monomorphic =>
    exact .inhabited cv p typeName hint (keep _ _ stored) levels witness (keep _ _ found) type monomorphic

/-! ## The unary and parameter identities from the environment agreement -/

theorem identityUnary_of_agreement {source : Environment} {n : Names} {env : ConLeche.Env}
    (agree : EnvironmentAgreement source n env) {i q : Nat} {t : Expr}
    (hty : source.constType i 1 t q) (hv : source.constValue i (.lam (.sort (.param 0)) (.bvar 0)) q)
    (elig : source.natOpClass i = 0 ∧ source.eliminator i = false) :
    IdentityAt env.find? (n.constant i) 1 := by
  obtain ⟨ci, hit, hlen, -, -⟩ := agree.typeLookup i 1 q t hty
  obtain ⟨cv, hint, hit'⟩ := agree.definitionLookup i 1 q t _ hty hv (Or.inl elig)
  have same := Option.some.inj (hit.symm.trans hit')
  subst same
  obtain ⟨p, hp0⟩ := List.length_eq_one_iff.mp hlen
  have hp : cv.levelParams = [p] := hp0
  refine .unary cv p hint ?_ hp
  rw [hp] at hit'
  simpa [term, declarationNames, level] using hit'

theorem identityParameter_of_agreement {source : Environment} {n : Names} {env : ConLeche.Env}
    (agree : EnvironmentAgreement source n env) {i q : Nat} {t : Expr}
    (hty : source.constType i 1 t q)
    (hv : source.constValue i (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1))) q)
    (elig : source.natOpClass i = 0 ∧ source.eliminator i = false) :
    IdentityAt env.find? (n.constant i) 2 := by
  obtain ⟨ci, hit, hlen, -, -⟩ := agree.typeLookup i 1 q t hty
  obtain ⟨cv, hint, hit'⟩ := agree.definitionLookup i 1 q t _ hty hv (Or.inl elig)
  have same := Option.some.inj (hit.symm.trans hit')
  subst same
  obtain ⟨p, hp0⟩ := List.length_eq_one_iff.mp hlen
  have hp : cv.levelParams = [p] := hp0
  refine .parameter cv p hint ?_ hp
  rw [hp] at hit'
  simpa [term, declarationNames, level] using hit'


/-! ## The `autoParam` helper -/

open VLean.Core.Families.Nested (PublicBlock SourceGroup SourceMember)
open VLean.FamilySoundness.NestedSourcesBridge (GroupStored)
open VLean.Core.Admission.Reserved (autoParamMatches)

/-- **The inhabited identity of `autoParam`** at its target name, from the raw positive match
`autoParamMatches prior d`, the environment agreement at the point's own slot (its published type and value,
neither a primitive nor an eliminator), the stored families of the prior nested blocks and the history
naming of the `missing` constructor below the target name of `Lean.Syntax`. The stored constructor of the
`Syntax` member supplies the witness: its stored type is the translated `const s []`, and its level
parameters are those of the block's universe count, none. -/
theorem autoParam_inhabited {source : Environment} {n : Names} {env : ConLeche.Env}
    {before : Families.Context} {prior : List PublicBlock} {d : Point} {q : Nat}
    (matched : autoParamMatches prior d = true)
    (agree : EnvironmentAgreement source n env)
    (hty : source.constType d.index d.universes d.type q)
    (hv : ∀ v, d.value.body? = some v → source.constValue d.index v q)
    (elig : source.natOpClass d.index = 0 ∧ source.eliminator d.index = false)
    (stored : ∀ p ∈ prior, GroupStored n env before (SourceGroup.ofBlock p.original))
    (named : ∀ p ∈ prior, ∀ m ∈ p.original.members, ∀ c ∈ m.ctors,
      c.name = m.former.name.str "missing" →
        n.constant c.index = (n.constant m.former.index).str "missing")
    (pinned : n.constant d.index = ConLeche.autoParamName) :
    IdentityAt env.find? ConLeche.autoParamName 2 := by
  obtain ⟨-, huni, s, hty', hval', p, hp, hu0, -, m, hm, hi, -, c, hc, hcn, -, hct⟩ :=
    VLean.TermAdmission.autoParamMatches_extract matched
  have hvs : source.constValue d.index
      (.lam (.sort (.param 0)) (.lam (.const s []) (.bvar 1))) q :=
    hv _ (by rw [hval']; rfl)
  obtain ⟨ci, hit, hlen, -, -⟩ := agree.typeLookup d.index d.universes q d.type hty
  obtain ⟨cv, hint, hit'⟩ := agree.definitionLookup d.index d.universes q d.type _ hty hvs (Or.inl elig)
  have same := Option.some.inj (hit.symm.trans hit')
  subst same
  rw [huni] at hlen
  obtain ⟨P, hP0⟩ := List.length_eq_one_iff.mp hlen
  have hP : cv.levelParams = [P] := hP0
  -- the stored `missing` constructor of the prior `Syntax` member
  let sm : SourceMember := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩
  have hsm : sm ∈ (SourceGroup.ofBlock p.original).members :=
    List.mem_map.mpr ⟨m, hm, rfl⟩
  have hc' : c.toConstant ∈ sm.ctors := List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨cvw, nf, hfind, hlps, hwty, -⟩ := (stored p hp).ctor sm hsm c.toConstant hc'
  have hnamed := named p hp m hm c hc hcn
  have hfind' : env.find? ((n.constant s).str "missing") = some (.ctorInfo cvw p.original.numParams nf
      (n.constant m.former.index)) := by
    rw [← hi, ← hnamed]; exact hfind
  have hlps' : cvw.levelParams = [] := by
    rw [hlps]
    show VLean.Core.Families.Nested.PublicCheck.formals p.original.numUniverses = []
    rw [hu0]; rfl
  have hwty' : cvw.type = .const (n.constant s) [] := by
    rw [hwty, hlps']
    have : c.toConstant.type = .const s [] := hct
    rw [this]
    simp [term, declarationNames]
  rw [← pinned]
  refine .inhabited cv P (n.constant s) hint ?_ hP (.ctorInfo cvw p.original.numParams nf
    (n.constant m.former.index)) hfind' hwty' hlps'
  rw [hP] at hit'
  simpa [term, declarationNames, level] using hit'


/-! ## The roles from the identity readings of the slots -/

theorem annotations_unary {h : Reserved.History} {i : Nat} (hi : Reserved.annotations h i = some 1) :
    ∃ k, h i = some k ∧ (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) := by
  unfold Reserved.annotations at hi
  cases hk : h i with
  | none => simp [hk] at hi
  | some k =>
    simp only [hk, Option.bind_some] at hi
    refine ⟨k, rfl, ?_⟩
    by_cases h2 : k = ConLeche.Name.str .anonymous "optParam" ∨ k = ConLeche.Name.str .anonymous "autoParam"
    · simp [h2] at hi
    · by_cases h1 : k = ConLeche.Name.str .anonymous "outParam" ∨ k = ConLeche.Name.str .anonymous "semiOutParam"
      · exact h1
      · simp [h2, h1] at hi

theorem annotations_binary {h : Reserved.History} {i : Nat} (hi : Reserved.annotations h i = some 2) :
    ∃ k, h i = some k ∧ (k = ConLeche.optParamName ∨ k = ConLeche.autoParamName) := by
  unfold Reserved.annotations at hi
  cases hk : h i with
  | none => simp [hk] at hi
  | some k =>
    simp only [hk, Option.bind_some] at hi
    refine ⟨k, rfl, ?_⟩
    by_cases h2 : k = ConLeche.Name.str .anonymous "optParam" ∨ k = ConLeche.Name.str .anonymous "autoParam"
    · exact h2
    · by_cases h1 : k = ConLeche.Name.str .anonymous "outParam" ∨ k = ConLeche.Name.str .anonymous "semiOutParam"
      · simp [h2, h1] at hi
      · simp [h2, h1] at hi

/-- **The annotation roles of a role column** from the pinned names of its slots and the identity readings
of the slots' names. The names are the history's (`historyNamesOnPrefix`); the identity readings are
derived per slot from the agreement (`identityUnary_of_agreement`, `identityParameter_of_agreement`) or, for
`autoParam`, from `autoParam_inhabited`. -/
theorem annotationRoles_of_identities {h : Reserved.History} {r : ConLeche.Name → ConLeche.Name}
    {n : Names} {find : ConLeche.Name → Option ConLeche.ConstantInfo}
    (hr : ∀ i, r (indexNames.constant i) = n.constant i)
    (pinned : ∀ i k, h i = some k →
      (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName ∨ k = ConLeche.optParamName ∨
        k = ConLeche.autoParamName) → n.constant i = k)
    (unary : ∀ i k, h i = some k → (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) →
      IdentityAt find k 1)
    (binary : ∀ i k, h i = some k → (k = ConLeche.optParamName ∨ k = ConLeche.autoParamName) →
      IdentityAt find k 2) :
    AnnotationRoles (Reserved.annotations h) r find where
  unary := fun i hi => by
    obtain ⟨k, hk, hrole⟩ := annotations_unary hi
    have hn := pinned i k hk (by rcases hrole with e | e <;> simp [e])
    rw [hr, hn]
    exact ⟨hrole, unary i k hk hrole⟩
  binary := fun i hi => by
    obtain ⟨k, hk, hrole⟩ := annotations_binary hi
    have hn := pinned i k hk (by rcases hrole with e | e <;> simp [e])
    rw [hr, hn]
    exact ⟨hrole, binary i k hk hrole⟩


theorem annotationRoles_keeps {ann : Nat → Option Nat} {r : ConLeche.Name → ConLeche.Name}
    {find find' : ConLeche.Name → Option ConLeche.ConstantInfo} (roles : AnnotationRoles ann r find)
    (keep : ∀ x ci, find x = some ci → find' x = some ci) : AnnotationRoles ann r find' where
  unary := fun i hi => ⟨(roles.unary i hi).1, identityAt_keeps (roles.unary i hi).2 keep⟩
  binary := fun i hi => ⟨(roles.binary i hi).1, identityAt_keeps (roles.binary i hi).2 keep⟩

/-! ## At the history -/

open VLean.TermAdmission (historyNames historyNamesOnPrefix)

/-- **The role names of the preceding history are pinned at the history naming.** -/
theorem annotation_pinned {xs prior : List Declaration} {Γ₀ : Families.Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (aux : List ConLeche.Name) :
    ∀ i k, canonical prior i = some k →
      (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName ∨ k = ConLeche.optParamName ∨
        k = ConLeche.autoParamName) → (historyNames xs aux).constant i = k := by
  intro i k hit hk
  apply historyNamesOnPrefix full suffix aux hit
  apply List.mem_append_left
  rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- **The annotation roles of the preceding history**, from the identity readings of its role slots. -/
theorem annotationRoles_history {xs prior : List Declaration} {Γ₀ : Families.Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (aux : List ConLeche.Name)
    {r : ConLeche.Name → ConLeche.Name} {find : ConLeche.Name → Option ConLeche.ConstantInfo}
    (hr : ∀ i, r (indexNames.constant i) = (historyNames xs aux).constant i)
    (unary : ∀ i k, canonical prior i = some k →
      (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) → IdentityAt find k 1)
    (binary : ∀ i k, canonical prior i = some k →
      (k = ConLeche.optParamName ∨ k = ConLeche.autoParamName) → IdentityAt find k 2) :
    AnnotationRoles (Reserved.annotations (canonical prior)) r find :=
  annotationRoles_of_identities hr (annotation_pinned full suffix aux) unary binary


/-- **The role slots' source facts**: a published point of arity one at the slot, whose value is the
identity of the reserved wrapper, neither a primitive nor an eliminator. At the current history these are
the facts of the admitted `optParam`, `outParam` and `semiOutParam` points. -/
def UnarySlot (Γ : Families.Context) (i : Nat) : Prop :=
  ∃ (t : Expr) (q : Nat), Γ.1.constType i 1 t q ∧ Γ.1.constValue i (.lam (.sort (.param 0)) (.bvar 0)) q ∧
    Γ.1.natOpClass i = 0 ∧ Γ.1.eliminator i = false

def ParameterSlot (Γ : Families.Context) (i : Nat) : Prop :=
  ∃ (t : Expr) (q : Nat), Γ.1.constType i 1 t q ∧
    Γ.1.constValue i (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 1))) q ∧
    Γ.1.natOpClass i = 0 ∧ Γ.1.eliminator i = false

/-- **The annotation roles of the preceding history**, from the source facts of its role slots at the
prefix's context, the environment agreement at the history naming, and the `autoParam` identity (supplied
by `autoParam_inhabited`). -/
theorem annotationRoles_of_slots {xs prior : List Declaration} {Γ₀ before : Families.Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (aux : List ConLeche.Name)
    {env : ConLeche.Env} (agree : EnvironmentAgreement before.1 (historyNames xs aux) env)
    {r : ConLeche.Name → ConLeche.Name}
    (hr : ∀ i, r (indexNames.constant i) = (historyNames xs aux).constant i)
    (unary : ∀ i k, canonical prior i = some k →
      (k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName) → UnarySlot before i)
    (opt : ∀ i, canonical prior i = some ConLeche.optParamName → ParameterSlot before i)
    (auto : ∀ i, canonical prior i = some ConLeche.autoParamName →
      IdentityAt env.find? ConLeche.autoParamName 2) :
    AnnotationRoles (Reserved.annotations (canonical prior)) r env.find? := by
  refine annotationRoles_history full suffix aux hr ?_ ?_
  · intro i k hk hrole
    obtain ⟨t, q, hty, hv, e1, e2⟩ := unary i k hk hrole
    have := identityUnary_of_agreement agree hty hv ⟨e1, e2⟩
    rwa [annotation_pinned full suffix aux i k hk (by rcases hrole with e | e <;> simp [e])] at this
  · intro i k hk hrole
    rcases hrole with rfl | rfl
    · obtain ⟨t, q, hty, hv, e1, e2⟩ := opt i hk
      have := identityParameter_of_agreement agree hty hv ⟨e1, e2⟩
      rwa [annotation_pinned full suffix aux i _ hk (by simp)] at this
    · exact auto i hk

end VLean.FamilySoundness.NestedRelaxedAnnotationRoles
