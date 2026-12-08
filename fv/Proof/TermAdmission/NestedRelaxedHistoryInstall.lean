import Proof.TermAdmission.NestedHistoryInstall
import Proof.Families.NestedRelaxedMetadata
import Proof.Families.NestedRelaxedBundleAgreements
import Proof.TermAdmission.Ownership

/-!
# Extending a history by an accepted relaxed nested block

`HistoryModel.nestedExtensionOfPublication` extends the complete history invariant by an accepted nested
installation from the public facts of the publication, the installation (`checkDecl … = .ok E`), the public
syntax readings and majors, and the absence of reserved roles. A raw `RelaxedCertificate` supplies every
public input of it and needs nothing of the private certificate's shadow, layout or auxiliary data:

* the publication is `RelaxedCertificate.toPublication` (hidden list empty);
* the readings and majors are `publicReadings`, `publicMajors` and the block's reading is
  `readBlock_relaxed` at the history naming, parsed by `RelaxedCertificate.parsed`;
* the roles of the block are none when its constants carry no protected name
  (`rolesNone_of_unprotected`), the approved premise at the current dispatcher;
* the owners of the prefix come from its admission (`owned`); the constructor arities of the prefix
  (`CtorArity before`) are an argument, since their derivation from `Admits` (`ctorArity_admits`) lives in
  `NestedLegacyPublication`, which does not build against the current strict `Certificate`;
* the injectivity, the unreserved record names and the pinned names are the history naming's.

The only inputs outside the certificate and the history are the checker's acceptance of the block's
records at the prefix environment (a theorem-side output, here an argument) and the `Nat` basis facts of the
prefix environment. The step is generic over the prefix history, so it serves the eventual activation of
`Admits.nested` for the raw certificate: there the prefix is the previous `Admits` and the certificate's
`sources` equation is `groups = sourceGroups prior`.

* `HistoryModel.nestedExtensionRelaxed`: the extension with the stored block and its iota reads;
* `HistoryModel.nestedReadyRelaxed`: the extended model is `NestedReady` when the prefix is;
* `ofBlock_mem_sourceGroups`: the block is a public source group of the extended history.
-/

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche (BlockShape ConstantInfo Env)
open ConLeche.Model ConLeche.Sem
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.FamilySoundness.NestedCheckedInstall (ParsedNested)
open VLean.FamilySoundness.NestedRelaxedBundleAgreements (HN hn_inj)

section Relaxed
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior final : List Declaration} {Γ₀ before after : Context} {groups : List SourceGroup}
  {p : PublicBlock} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {a : Nat → List Nat → V} {base : ConLeche.Env}

/-- **The extension by an accepted relaxed nested block.** -/
theorem HistoryModel.nestedExtensionRelaxed {E : ConLeche.Env}
    (hist : Admits xs Γ₀) (suffix : (.nested p :: prior) <:+ xs) (previous : Admits prior before)
    (s : HistoryModel V prior before (HN xs base) a base)
    (arity : NestedAgreements.CtorArity before)
    (cert : PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior)) annotations groups before p
      src w after)
    (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    (nat : NatFacts s.env)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p (HN xs base)) p.original.numParams) = .ok E) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (HN xs base) ex.after.env p ∧ NestedIotaReads ex.after.model.normalize (HN xs base) p := by
  have hread := VLean.FamilySoundness.NestedPublicShape.readBlock_relaxed cert (HN xs base)
    (hn_inj hist base)
  exact s.nestedExtensionOfPublication (owned previous).1 arity
    cert.toPublication hread
    (cert.parsed (HN xs base) (fun i j h => hn_inj hist base i j h) hread) accepted nat
    (nestedRecordsUnreserved hist (suffix.subset (.head _)) _) cert.publicReadings cert.publicMajors
    (rolesNone_of_unprotected unprotected)
    (fun _ _ found prot => historyNamesOnPrefix hist suffix _ found (List.mem_append_left _ prot))

/-- **The extended model is `NestedReady`** when the prefix is: the old blocks' stored data and iota reads
carry across the extension's `Keeps` and agreement, and the new block's are those of the step. -/
theorem HistoryModel.nestedReadyRelaxed {E : ConLeche.Env}
    (hist : Admits xs Γ₀) (suffix : (.nested p :: prior) <:+ xs) (previous : Admits prior before)
    (s : HistoryModel V prior before (HN xs base) a base)
    (arity : NestedAgreements.CtorArity before)
    (cert : PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior)) annotations groups before p
      src w after)
    (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    (nat : NatFacts s.env) (ready : s.NestedReady)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p (HN xs base)) p.original.numParams) = .ok E) :
    ∃ ex : s.Extension (.nested p :: prior) after, ex.after.NestedReady := by
  obtain ⟨ex, stored, reads⟩ :=
    s.nestedExtensionRelaxed hist suffix previous arity cert unprotected nat accepted
  exact ⟨ex, ready.cons ex.keep ex.agree (fun q hq => by
    obtain rfl := Declaration.nested.inj hq
    exact ⟨stored, reads⟩)⟩

/-- **The block is a public source group of the extended history.** -/
theorem ofBlock_mem_sourceGroups (p : PublicBlock) (prior : List Declaration) :
    SourceGroup.ofBlock p.original ∈ sourceGroups (.nested p :: prior) := by
  simp [sourceGroups]

/-- **The approved premise from the history's nested-unprotected reading.** -/
theorem unprotected_of_history {xs prior : List Declaration} {p : PublicBlock}
    (unprotected : NestedUnprotected xs) (suffix : (.nested p :: prior) <:+ xs) :
    ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames :=
  unprotected p (suffix.subset (.head _))

end Relaxed

end VLean.TermAdmission
