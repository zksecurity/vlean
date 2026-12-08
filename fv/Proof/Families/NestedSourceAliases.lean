import Proof.Families.NestedStageViews
import Proof.Families.NestedSourceDefinitions
import Proof.Families.NestedPublicRowsRename
import ConLeche.Model.Copies

/-!
Transparent aliases in the finite source table have their bodies justified by
the existing same-provider definition agreement. Type-only entries never
provide an alias lookup. Family lookup metadata is consumed separately.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedSourcesBridge

theorem sources_aliasLookups {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) {n : Names} {env : ConLeche.Env}
    (agree : EnvironmentAgreement before.1 n env) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i)
    (families : FamilyLookups r source.environment.find? env.find?) :
    AliasLookups r source.environment env := by
  constructor
  · intro N cv val hint found monomorphic
    obtain ⟨entry, he, same, named⟩ := env_find_entry source found
    cases entry with
    | typeOnly => cases same
    | former => cases same
    | ctor => cases same
    | alias i target u =>
      simp only [SourceEntry.record, ConLeche.ConstantInfo.defnInfo.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      obtain ⟨_, _, kind, prim, elim, q, typed, value⟩ := source.valid _ he
      obtain ⟨cv', hint', hit⟩ := agree.definitionLookup i 0 q (.sort u) (.const target []) typed value
        (.inl ⟨prim, elim⟩)
      obtain ⟨ci, hitTy, arity, nd, ty⟩ := agree.typeLookup i 0 q (.sort u) typed
      have ciEq := Option.some.inj (hitTy.symm.trans hit)
      subst ci
      change cv'.type = term (declarationNames n cv'.levelParams) id (.sort u) at ty
      have nilParams : cv'.levelParams = [] := List.length_eq_zero_iff.mp arity
      have named' : N = indexNames.constant i := named
      rw [named', hr i]
      refine ⟨cv', hint', ?_, ?_, ?_⟩
      · simpa [term, declarationNames, renameExpr, hr target] using hit
      · simpa [SourceEntry.value, SourceEntry.arity, formals] using nilParams
      · rw [ty]
        rw [nilParams]
        exact (rename_term_decl r n hr [] (.sort u)).symm
    | definition i arity type body =>
      simp only [SourceEntry.record, ConLeche.ConstantInfo.defnInfo.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      have zero : arity = 0 := by
        change formals arity = [] at monomorphic
        have lengths := congrArg List.length monomorphic
        simpa only [formals_length, List.length_nil] using lengths
      subst arity
      obtain ⟨cv', hint', hit, arity, nd, ty⟩ :=
        VLean.FamilySoundness.NestedSourceDefinitions.definition_stored source agree he
      have nilParams : cv'.levelParams = [] := List.length_eq_zero_iff.mp arity
      rw [named, SourceEntry.index, hr i]
      refine ⟨cv', hint', ?_, ?_, ?_⟩
      · rw [nilParams] at hit
        simpa only [encode, formals, List.range_zero, List.map_nil,
          rename_term_decl r n hr [] body] using hit
      · simpa [SourceEntry.value, SourceEntry.arity, formals] using nilParams
      · rw [ty, nilParams]
        exact (rename_term_decl r n hr [] type).symm
  · intro C cv caps found
    obtain ⟨caps', hit, _, _, _⟩ := families.former C cv caps found
    exact ⟨_, caps', hit, by simp [renameConstantVal], rfl⟩

end VLean.Core.Families.Nested.PublicCheck
