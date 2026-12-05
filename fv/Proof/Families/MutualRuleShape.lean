import Proof.Families.MutualFrame
import Proof.Families.MutualCounts
import Proof.Families.MutualRecursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- The recursor types of the block, by member position. Out-of-range
positions are irrelevant to the members of the block. -/
def mutualRecursorTypes (b : Block) (n : Names) (c : Nat) : ConLeche.Expr :=
  if h : c < b.members.length then (b.members[c].recursor.translate n b.recFormals).type else .sort .zero

theorem mutualRecursorTypes_at (b : Block) (n : Names) (i : Fin b.members.length) :
    mutualRecursorTypes b n i = (b.members[i].recursor.translate n b.recFormals).type := by
  simp [mutualRecursorTypes,i.isLt]

end VLean.Core.Families
