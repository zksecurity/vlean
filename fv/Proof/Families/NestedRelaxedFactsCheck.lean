import Proof.Families.NestedRelaxedBuild
import Proof.Families.NestedPublicSourceFresh

/-! Complete certificate construction at the explicit finite-fact context.
All support, literal, freshness and constructor-data premises of the
validator are derived here. This does not assert that a metadata-derived
fact context is the context of an admitted preceding history. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedFactsCheck
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicSourceCertificate
open VLean.FamilySoundness.NestedPublicSourceFresh VLean.FamilySoundness.NestedRelaxedGate
open VLean.FamilySoundness.NestedRelaxedBuild

/-- A successful result carries the complete raw certificate at exactly
`Fact.context F`. No support or freshness hypothesis is assumed. -/
def factsCheck (F : List Fact) {groups : List SourceGroup} (roles : Roles)
    (annotations : Nat → Option Nat) (p : PublicBlock) (src : Sources (Fact.context F) groups)
    (G : GateCfg) :
    Option { w : RelaxedWitness // RelaxedCertificate roles annotations groups (Fact.context F) p
      src w (p.published (Fact.context F) roles) } :=
  if hf : functionalB F = true then
    if hs : slotsValidB F G = true then
      if hp : freshB F p = true then
        let hold := holds_context (functionalB_sound hf)
        match h : relaxedCheck roles p src G annotations (hasCtorData F) with
        | none => none
        | some w => some ⟨w, relaxedCheck_sound roles p src G annotations (hasCtorData F)
            (entries_of_slotsValidB hold hs) (headSupport_beforeBundle src p)
            (headSupport_formerBundle roles src p) (headSupport_ctorRowBundle roles src p)
            (headSupport_ctorRecBundle roles src p) (headSupport_rulesBundle roles src p)
            (fresh_of_freshB hp) (fun _ _ _ hc => hasCtorData_sound hold hc) h⟩
      else none
    else none
  else none

end VLean.FamilySoundness.NestedRelaxedFactsCheck
