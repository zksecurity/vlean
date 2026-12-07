/- The strengthened history checks the extra premises at each nested
   publication. The raw history remains available for circuit comparison. -/
import Spec.TermAdmission.Admitted
import Spec.Rules.Families.NestedAgreement
import Spec.Rules.Families.NestedReadings
import Spec.Rules.Families.NestedMajors

set_option autoImplicit false
namespace VLean.Core.Admission
open Families (Context)
open Families.Nested (AllCopiedFieldsAgree PublicReadings PublicMajors)

inductive HasNestedChecks : {xs : List Declaration} → {Γ : Context} → Admits xs Γ → Prop where
  | empty : HasNestedChecks Admits.empty
  | point {prior before after d} {previous : Admits prior before} {names step}
      (prev : HasNestedChecks previous) : HasNestedChecks (@Admits.point prior before after d previous names step)
  | quotient {prior before after d} {previous : Admits prior before} {names step}
      (prev : HasNestedChecks previous) : HasNestedChecks (@Admits.quotient prior before after d previous names step)
  | family {prior before after b} {previous : Admits prior before} {fresh names authentic step}
      (prev : HasNestedChecks previous) :
      HasNestedChecks (@Admits.family prior before after b previous fresh names authentic step)
  | nested {prior after p c shadow layout aux} {previous : Admits prior c.before}
      {sources names privateNames authentic step}
      (prev : HasNestedChecks previous)
      -- added: the public reader's literal counts and recursive flag.
      (readings : PublicReadings p)
      -- added: literal major binders identify the public firing domains.
      (majors : PublicMajors p)
      -- added: the restored recursive fields of every pair of copies of
      -- the same old constructor must agree.
      (copiesAgree : AllCopiedFieldsAgree c p shadow layout aux) :
      HasNestedChecks (@Admits.nested prior after p c shadow layout aux previous sources names privateNames
        authentic step)

def StrengthenedAdmits (xs : List Declaration) (Γ : Context) : Prop :=
  ∃ h : Admits xs Γ, HasNestedChecks h

end VLean.Core.Admission
