/- Historical support for the retired nested rules, retained as proof-side audit data.
This module is not part of the trusted admission rule. -/
/- Additional literal readings of public recursor major binders. The
   original major keeps the former's levels and leading parameters;
   an auxiliary major has an outside head. These are positive Pi and
   application-spine walks, separate from the raw circuit mirror. -/
import Spec.Rules.Families.NestedPublicData
import Spec.Rules.Families.Opening

set_option autoImplicit false
namespace VLean.Core.Families.Nested

/-- The variables the leading parameters have at the major binder, when `mi` binders precede it. -/
def leadingParamBvars (np mi : Nat) : List Expr :=
  (List.range np).map fun j => .bvar (mi - 1 - j)

structure PublicMajors (p : PublicBlock) : Prop where
  /-- the major of an original member's recursor is the member's former at the block's universes,
  applied first to the leading parameters -/
  -- added: the original rule fires at its own former and leading parameters.
  original : ∀ m ∈ p.original.members, ∃ dom body args,
    PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index (universes p.original.numUniverses p.original.large.toNat)) args ∧
    args.take p.original.numParams = leadingParamBvars p.original.numParams (p.recPrefix + m.numIndices)
  /-- the major of an auxiliary recursor is headed by a constant that is no former of the block -/
  -- added: auxiliary majors are literal outside applications.
  auxiliary : ∀ a ∈ p.auxiliary, ∃ dom body h us args,
    PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
    Spine dom (.const h us) args ∧ h ∉ p.original.members.map (·.former.index)

end VLean.Core.Families.Nested

