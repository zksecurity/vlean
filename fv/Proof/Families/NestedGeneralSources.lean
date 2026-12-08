import Proof.Families.NestedSourcesBridge
import Proof.Families.NestedWrapperCompare
import Proof.CoreSoundness.Agreements.Environment

/-!
# General stored definitions as source entries

The Spec's `SourceEntry.alias` stores only nullary aliases, so it cannot supply a parameter wrapper such
as `optParam` or `autoParam`. A `DefinitionEntry` is the proof-side record of a stored definition of
any arity: its slot index, universe count, raw type and raw body, encoded at the positional name with
the positional formals. It is valid at a context when the type and body are within the arity, the slot
is a definition (no `Nat` class, no eliminator) and the context publishes the type and the value at
one provider.

For such entries this file proves:

* the extended table is still a source view (`extendDefs_sourceView`);
* the agreed target stores the definition at the internal name, with the translated type and body
  at the target's own formals (`definition_lookup`), and the body specializes, at any levels, to the
  renamed specialization of the source's (`definition_value_rename`): the formals of the two sides
  differ, only their specializations are compared;
* a wrapper shaped entry has a `WrapperDef` at the target (`wrapperDef_of_entry`).

No name oracle and no checker run is used. Literal support (`Nat`, `String` slots) is separate.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedGeneralSources
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness
open VLean.Core.Families.Nested.PublicCheck (indexNames formals encode Syntax)
open VLean.FamilySoundness.NestedSourceView (SourceView termI instantiate_term rename_termI)
open VLean.FamilySoundness.NestedSourceEnv (find_name find_mem)
open VLean.FamilySoundness.NestedSourcesBridge (formals_nodup formals_length)

/-- A stored definition of any arity, as raw positive data. -/
structure DefinitionEntry where
  index : Nat
  arity : Nat
  type : VLean.Expr
  body : VLean.Expr

def DefinitionEntry.value (e : DefinitionEntry) : ConLeche.ConstantVal :=
  ⟨indexNames.constant e.index, formals e.arity, encode (formals e.arity) e.type⟩

/-- Its record at the positional names. The hint plays no part. -/
def DefinitionEntry.record (e : DefinitionEntry) : ConLeche.ConstantInfo :=
  .defnInfo e.value (encode (formals e.arity) e.body) .abbrev

def DefinitionEntry.valid (before : Context) (e : DefinitionEntry) : Prop :=
  Syntax e.arity e.type ∧ Syntax e.arity e.body ∧ before.1.kind e.index = .definition ∧
    before.1.natOpClass e.index = 0 ∧ before.1.eliminator e.index = false ∧
    ∃ q, before.1.constType e.index e.arity e.type q ∧ before.1.constValue e.index e.body q

/-- The table extended by definition records. -/
def extendDefs (env : ConLeche.Env) (es : List DefinitionEntry) : ConLeche.Env :=
  ⟨env.consts ++ es.map DefinitionEntry.record, env.tables⟩

theorem DefinitionEntry.record_cv (e : DefinitionEntry) : e.record.toConstantVal = e.value := rfl

theorem DefinitionEntry.record_name (e : DefinitionEntry) :
    e.record.name = indexNames.constant e.index := rfl

/-! ## The extended table is a source view -/

theorem extendDefs_sourceView {before : Context} {env : ConLeche.Env}
    (h : SourceView before.1 indexNames env) (es : List DefinitionEntry)
    (valid : ∀ e ∈ es, e.valid before) : SourceView before.1 indexNames (extendDefs env es) := by
  intro key ci found
  have hn := find_name found
  change (env.consts ++ es.map DefinitionEntry.record).find? (fun x => x.name == key) = some ci at found
  rw [List.find?_append] at found
  cases old : env.consts.find? (fun x => x.name == key) with
  | some oldci =>
    rw [old] at found
    have same : oldci = ci := Option.some.inj found
    subst same
    exact h key oldci old
  | none =>
    rw [old] at found
    have mem : ci ∈ es.map DefinitionEntry.record := List.mem_of_find?_eq_some found
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    obtain ⟨lt, lb, -, -, -, q, ht, -⟩ := valid e he
    refine ⟨e.index, e.arity, q, e.type, hn.symm, ht, ?_, ?_, ?_, lt.2.2, lt.2.1⟩
    · exact formals_nodup _
    · exact formals_length _
    · rfl

/-- A definition entry of a table with distinct, fresh indices is found at its positional name. -/
theorem extendDefs_find {env : ConLeche.Env} {es : List DefinitionEntry}
    (nd : (es.map DefinitionEntry.index).Nodup)
    (fresh : ∀ e ∈ es, ∀ ci ∈ env.consts, ci.name ≠ indexNames.constant e.index)
    {e : DefinitionEntry} (he : e ∈ es) :
    (extendDefs env es).find? (indexNames.constant e.index) = some e.record := by
  unfold ConLeche.Env.find? extendDefs
  simp only
  rw [List.find?_append]
  have none : env.consts.find? (fun x => x.name == indexNames.constant e.index) = none := by
    rw [List.find?_eq_none]
    intro ci hci hb
    exact fresh e he ci hci (by simpa using hb)
  rw [none, Option.none_or]
  have names : (es.map DefinitionEntry.record).map ConLeche.ConstantInfo.name =
      (es.map DefinitionEntry.index).map indexNames.constant := by
    simp [List.map_map, Function.comp_def, DefinitionEntry.record_name]
  have nd' : ((es.map DefinitionEntry.record).map ConLeche.ConstantInfo.name).Nodup := by
    rw [names]
    exact List.Pairwise.map _ (fun a b hab h => hab (by simpa [indexNames] using h)) nd
  have := VLean.FamilySoundness.NestedSourceEnv.find_of_nodup _ nd' e.record (List.mem_map_of_mem he)
  simpa [DefinitionEntry.record_name] using this

/-! ## The target stores the definition -/

section Target
variable {before : Context} {n : Names} {E : ConLeche.Env}
  (agree : EnvironmentAgreement before.1 n E) {e : DefinitionEntry} (valid : e.valid before)

include agree valid in
/-- **The agreed target stores a general definition**, with the translated type and body at its own
formals. -/
theorem definition_lookup :
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      E.find? (n.constant e.index) = some (.defnInfo cv
        (term (declarationNames n cv.levelParams) id e.body) hint) ∧
      cv.levelParams.length = e.arity ∧ cv.levelParams.Nodup ∧
      cv.type = term (declarationNames n cv.levelParams) id e.type := by
  obtain ⟨-, -, -, hnat, helim, q, ht, hv⟩ := valid
  obtain ⟨ci, hci, len, nd, ty⟩ := agree.typeLookup e.index e.arity q e.type ht
  obtain ⟨cv, hint, hdef⟩ := agree.definitionLookup e.index e.arity q e.type e.body ht hv
    (Or.inl ⟨hnat, helim⟩)
  rw [hci] at hdef
  have same := Option.some.inj hdef
  subst same
  exact ⟨cv, hint, hci, len, nd, ty⟩

include agree valid in
/-- **The value renames**: at any levels, the target's body specializes to the renamed specialization
of the source's body. -/
theorem definition_value_rename (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ c, r (indexNames.constant c) = n.constant c) :
    ∃ (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
      E.find? (r (indexNames.constant e.index)) = some (.defnInfo cv value hint) ∧
      cv.levelParams.length = e.arity ∧
      ∀ us : List ConLeche.Level, us.length = e.arity →
        value.instantiateLevelParams cv.levelParams us =
          VLean.TermAdmission.PublicRename.renameExpr r id
            ((encode (formals e.arity) e.body).instantiateLevelParams (formals e.arity) us) := by
  obtain ⟨cv, hint, hfind, len, nd, -⟩ := definition_lookup agree valid
  obtain ⟨-, lb, -⟩ := valid
  refine ⟨cv, _, hint, by rw [hr]; exact hfind, len, ?_⟩
  intro us hus
  have hl1 : us.length = cv.levelParams.length := by rw [len]; exact hus
  have hl2 : us.length = (formals e.arity).length := by rw [formals_length]; exact hus
  have e1 := instantiate_term n cv.levelParams us nd hl1 e.body (by rw [len]; exact lb.2.2)
  have e2 := instantiate_term indexNames (formals e.arity) us (formals_nodup _) hl2 e.body
    (by rw [formals_length]; exact lb.2.2)
  have e3 := rename_termI r indexNames n hr us e.body
  rw [e1]
  change termI n us e.body = _
  rw [show (encode (formals e.arity) e.body) = term (declarationNames indexNames (formals e.arity)) id e.body
    from rfl, e2, e3]

open VLean.FamilySoundness.NestedWrapperCompare (WrapperDef)

include agree valid in
/-- **A wrapper-shaped entry is an authenticated wrapper at the target.** The raw entry has one
universe, body `fun (α : Sort 0) (_ : S) => α` (as `optParam` and `autoParam` do) and a two-binder
`∀` type ending in a sort; the target's own formal `u` replaces the positional one. -/
theorem wrapperDef_of_entry (S A₁ A₂ : VLean.Expr) (v : VLean.Level)
    (harity : e.arity = 1)
    (hbody : e.body = .lam (.sort (.param 0)) (.lam S (.bvar 1)))
    (htype : e.type = .pi A₁ (.pi A₂ (.sort v))) :
    ∃ (u : ConLeche.Name) (S' : ConLeche.Expr), WrapperDef E (n.constant e.index) u S' := by
  obtain ⟨cv, hint, hfind, len, nd, ty⟩ := definition_lookup agree valid
  obtain ⟨u, hu⟩ : ∃ u, cv.levelParams = [u] := by
    rw [harity] at len
    cases hl : cv.levelParams with
    | nil => rw [hl] at len; simp at len
    | cons u rest =>
      rw [hl] at len
      have : rest = [] := by simpa using len
      exact ⟨u, by rw [this]⟩
  refine ⟨u, term (declarationNames n [u]) id S, ?_⟩
  refine ⟨⟨cv, hint, term (declarationNames n [u]) id A₁, term (declarationNames n [u]) id A₂,
    level (declarationNames n [u]) v, ?_, hu, ?_⟩⟩
  · rw [hfind, hbody, hu]
    simp [term, level, declarationNames]
  · rw [ty, hu, htype]
    simp [term]

end Target

end VLean.FamilySoundness.NestedGeneralSources
