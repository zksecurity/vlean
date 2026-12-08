/- Proposed point authentication with the prior nested Syntax witness.

The ordinary records still use Reserved.pointMatches. The additional
autoParam identity is the positive reading in ReservedAutoParam, which
over-approximates the Rust pin and supplies the inhabitant needed for
annotation consumption. At activation the caller must supply exactly the
preceding nested declarations, never a caller-chosen witness list.

This dispatcher is not used by canonical, Admits or Covered yet. It is
kept separate from Reserved.lean so generated reserved records can evolve
independently. The reference-export link is checked by fv/verify.py. -/
import Spec.TermAdmission.Reserved
import Spec.TermAdmission.ReservedAutoParam

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved

def pointMatchesWithAutoParam (prior : List VLean.Core.Families.Nested.PublicBlock)
    (h : History) (d : Point) : Bool :=
  pointMatches h d || autoParamMatches prior d

end VLean.Core.Admission.Reserved
