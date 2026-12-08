import Proof.Families.NestedGeneralSources

/-!
Read a general definition from the finite public source table. Its type
and value are authenticated by one provider in the preceding context.
The target may use different universe-parameter names: specialized values
are compared, as in the source type lookup bridge.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSourceDefinitions
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.CoreSoundness VLean.FamilySoundness.NestedGeneralSources

theorem definition_valid {before : Context} {groups : List VLean.Core.Families.Nested.SourceGroup}
    (src : Sources before groups) {i arity : Nat} {type body : VLean.Expr}
    (member : SourceEntry.definition i arity type body ∈ src.entries) :
    DefinitionEntry.valid before ⟨i, arity, type, body⟩ := by
  obtain ⟨_, typeBounds, bodyBounds, kind, op, elim, provider, stored, value⟩ := src.valid _ member
  exact ⟨typeBounds, bodyBounds, kind, op, elim, provider, stored, value⟩

theorem definition_stored {before : Context} {groups : List VLean.Core.Families.Nested.SourceGroup}
    (src : Sources before groups) {n : Names} {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 n env) {i arity : Nat} {type body : VLean.Expr}
    (member : SourceEntry.definition i arity type body ∈ src.entries) :
    ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint),
      env.find? (n.constant i) = some (.defnInfo cv
        (term (declarationNames n cv.levelParams) id body) hint) ∧
      cv.levelParams.length = arity ∧ cv.levelParams.Nodup ∧
      cv.type = term (declarationNames n cv.levelParams) id type :=
  definition_lookup agree (definition_valid src member)

theorem definition_specializes {before : Context}
    {groups : List VLean.Core.Families.Nested.SourceGroup} (src : Sources before groups)
    {n : Names} {env : ConLeche.Env} (agree : EnvironmentAgreement before.1 n env)
    {i arity : Nat} {type body : VLean.Expr}
    (member : SourceEntry.definition i arity type body ∈ src.entries)
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ c, r (indexNames.constant c) = n.constant c) :
    ∃ (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
      env.find? (r (indexNames.constant i)) = some (.defnInfo cv value hint) ∧
      cv.levelParams.length = arity ∧
      ∀ us : List ConLeche.Level, us.length = arity →
        value.instantiateLevelParams cv.levelParams us =
          VLean.TermAdmission.PublicRename.renameExpr r id
            ((encode (formals arity) body).instantiateLevelParams (formals arity) us) :=
  definition_value_rename agree (definition_valid src member) r hr

end VLean.FamilySoundness.NestedSourceDefinitions
