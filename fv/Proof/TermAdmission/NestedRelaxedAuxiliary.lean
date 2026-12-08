import Proof.TermAdmission.NestedRelaxedAdvance

/-! The public nested extension over any of the verified auxiliary preludes.
Only the initial prelude's Nat lookups and nonanonymous names are needed;
the total renaming and the current environment's Nat facts are derived.
These are proof-side prelude properties, not certificate fields. -/

set_option autoImplicit false
set_option Elab.async false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model
open VLean.FamilySoundness.NestedRelaxedBundleAgreements (HN)

attribute [local irreducible] historyNames

theorem HistoryModel.extendPublicNestedThroughBasis
    {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before after : Context} {p : PublicBlock}
    {src : PublicCheck.Sources before (sourceGroups prior)} {w : PublicCheck.RelaxedWitness}
    (cert : PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior))
      (Reserved.annotations (canonical prior)) (sourceGroups prior) before p src w after)
    (hist : Admits xs Γ₀) (suffix : (.nested p :: prior) <:+ xs) (previous : Admits prior before)
    (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    (base : ConLeche.Env)
    (names : ∀ n ∈ base.consts.map (·.name), n ≠ ConLeche.Name.anonymous)
    (initialNat : Keeps SmallBasis.env base)
    {a : Nat → List Nat → V} (s : HistoryModel V prior before (HN xs base) a base)
    (ready : s.NestedReady) (keep : Keeps base s.env) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (HN xs base) ex.after.env p ∧
      NestedIotaReads ex.after.model.normalize (HN xs base) p ∧ ex.after.NestedReady := by
  obtain ⟨r, inj, hanon, hr⟩ :=
    TotalRename.historyTotalRename hist (base.consts.map (·.name)) names
  have nat : NatFacts s.env :=
    SmallBasis.natFactsOfKeeps (fun k ci hit => keep k ci (initialNat k ci hit))
  exact s.extendPublicNested cert hist suffix previous unprotected base r hr inj hanon ready nat

theorem publicNestedExtensionsAtThroughBasis
    {V : Type _} [ConLeche.SetTheory V]
    {xs : List Declaration} {final : Context} (hist : Admits xs final)
    (unprotected : NestedUnprotected xs) (base : ConLeche.Env)
    (names : ∀ n ∈ base.consts.map (·.name), n ≠ ConLeche.Name.anonymous)
    (initialNat : Keeps SmallBasis.env base) (a : Nat → List Nat → V) :
    SmallBasis.PublicNestedExtensionsAt V xs a base := by
  intro prior before after p src w suffix previous cert s keep ready
  obtain ⟨ex, stored, reads, _⟩ := s.extendPublicNestedThroughBasis cert hist suffix previous
    (unprotected p (suffix.subset (.head _))) base names initialNat ready keep
  exact ⟨ex, stored, reads⟩

end VLean.TermAdmission
