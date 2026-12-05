/- The declaration names recognized by the primitive and string rules. -/
import Spec.Rules.Environment
import ConLeche.Kernel.CoreDefs

set_option autoImplicit false
namespace VLean.Core

-- Names at the pinned string and list addresses used by rule/string.rs.
def stringName : StringPin → ConLeche.Name
  | .stringType => ConLeche.stringName
  | .ofList => ConLeche.stringOfListName
  | .listCons => ConLeche.listConsName
  | .listNil => ConLeche.listNilName
  | .charType => ConLeche.charName
  | .charOfNat => ConLeche.charOfNatName

-- Slot classification from store.rs nat_primitive_class and the order of the
-- fourteen binary addresses in reserved.rs. Agreement queries only classes 1–14.
def primitiveName : Nat → ConLeche.Name
  | 1 => ConLeche.natAddName
  | 2 => ConLeche.natSubName
  | 3 => ConLeche.natMulName
  | 4 => ConLeche.natDivName
  | 5 => ConLeche.natModName
  | 6 => ConLeche.natGcdName
  | 7 => ConLeche.natPowName
  | 8 => ConLeche.natBeqName
  | 9 => ConLeche.natBleName
  | 10 => ConLeche.natLandName
  | 11 => ConLeche.natLorName
  | 12 => ConLeche.natXorName
  | 13 => ConLeche.natShiftLeftName
  | 14 => ConLeche.natShiftRightName
  | _ => .anonymous

end VLean.Core
