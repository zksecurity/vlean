import Proof.Families.NestedRelaxedBlock
import Proof.TermAdmission.NestedRelaxedHistoryInstall
import Proof.TermAdmission.NestedCtorArity
import Proof.Families.NestedTotalRename

/-! The raw certificate extends the complete prefix model. The actual
declaration check is derived from the certificate, and constructor arities
are derived from the preceding admission. This module does not activate
the proposed nested rule. -/

set_option autoImplicit false
set_option Elab.async false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model
open VLean.FamilySoundness.NestedRelaxedBundleAgreements (HN)
open VLean.FamilySoundness.NestedRelaxedBlock (checkDecl_of_canonical_relaxed)

attribute [local irreducible] historyNames

/-- A raw public certificate supplies the entire nested extension step,
including the checked block and the public stored/iota invariant. The
unprotected-name premise prevents scoped nested names from acquiring
native reserved roles. -/
theorem HistoryModel.extendPublicNested
    {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before after : Context} {p : PublicBlock}
    {src : PublicCheck.Sources before (sourceGroups prior)} {w : PublicCheck.RelaxedWitness}
    (cert : PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior))
      (Reserved.annotations (canonical prior)) (sourceGroups prior) before p src w after)
    (hist : Admits xs Γ₀) (suffix : (.nested p :: prior) <:+ xs) (previous : Admits prior before)
    (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    (base : ConLeche.Env) {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (HN xs base) a base)
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = (HN xs base).constant i)
    (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)
    (ready : s.NestedReady) (nat : NatFacts s.env) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (HN xs base) ex.after.env p ∧
      NestedIotaReads ex.after.model.normalize (HN xs base) p ∧ ex.after.NestedReady := by
  have seen : Declaration.nested p ∈ xs := suffix.subset (.head _)
  have priorSuffix : prior <:+ xs := (List.suffix_cons _ _).trans suffix
  have accepted := checkDecl_of_canonical_relaxed cert hist priorSuffix previous seen base s r hr
    inj hanon ready
  obtain ⟨ex, stored, reads⟩ := s.nestedExtensionRelaxed hist suffix previous
    (NestedAgreements.ctorArity_admits previous) cert unprotected nat accepted
  refine ⟨ex, stored, reads, ?_⟩
  exact ready.cons ex.keep ex.agree (fun q hq => by
    obtain rfl := Declaration.nested.inj hq
    exact ⟨stored, reads⟩)

/-- At the standard small basis the total index renaming and native Nat
facts are derived. The caller supplies only the prefix invariant and
the raw public certificate. -/
theorem SmallBasis.extendPublicNested
    {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before after : Context} {p : PublicBlock}
    {src : PublicCheck.Sources before (sourceGroups prior)} {w : PublicCheck.RelaxedWitness}
    (cert : PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior))
      (Reserved.annotations (canonical prior)) (sourceGroups prior) before p src w after)
    (hist : Admits xs Γ₀) (suffix : (.nested p :: prior) <:+ xs) (previous : Admits prior before)
    (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    {a : Nat → List Nat → V} (s : HistoryModel V prior before (basisNames xs) a env)
    (ready : s.NestedReady) (basis : Keeps env s.env) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (basisNames xs) ex.after.env p ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) p ∧ ex.after.NestedReady := by
  have names : ∀ n ∈ env.consts.map (·.name), n ≠ ConLeche.Name.anonymous := by decide
  obtain ⟨r, inj, hanon, hr⟩ := TotalRename.historyTotalRename hist (env.consts.map (·.name)) names
  exact s.extendPublicNested cert hist suffix previous unprotected env r hr inj hanon ready
    (natFactsOfKeeps basis)

end VLean.TermAdmission
