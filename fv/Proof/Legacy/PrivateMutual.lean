/- The historical nested shadow stage, kept solely for proof-side audits.
The ordinary mutual admission model does not expose a private-stage mode. -/
import Spec.Rules.Families.Mutual
import Proof.Families.SwitchedTelescopes

set_option autoImplicit false
namespace VLean.Core.Families

def privateMutualStage (before : Context) (b : Block) (roles : Roles) (entries : List Entry) : Context :=
  let Γ := withTypes before b roles entries
  ({ Γ.1 with slotPrivate := fun i =>
    (b.entries.any fun e => e.constant.index == i) || before.1.slotPrivate i }, Γ.2)

structure PrivateMutualFamily (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (L : MutualLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:327 (a nonempty block); one member is the single-member rule.
  several : 2 ≤ b.members.length
  -- rule/family.rs:21–42
  formed : ∀ m ∈ b.members, ∃ u, HasSort before m.former.type u
  independent : ∀ m ∈ b.members, Occurs m.former.type (blockHeads b) false
  -- rule/family.rs:328–331,484 (one motive and one recursor per member)
  memberCount : L.members.length = b.members.length
  members : ∀ (i : Nat) m ml, b.members[i]? = some m → L.members[i]? = some ml →
    MutualMemberCheckWith annotations (privateMutualStage before b roles b.formers)
      (privateMutualStage before b roles b.entries) b L i m ml added
  -- rule/family.rs:558–561,594–598,687,722
  recursive : b.recursive = L.members.any fun ml => ml.ctors.any (·.recursive)
  -- rule/family.rs:385–393: with two members subsingleton elimination is off.
  large : b.large = positive L.blockLevel


end VLean.Core.Families
