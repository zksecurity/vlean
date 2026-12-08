import Spec.Rules.Families.NestedPublicData
import Proof.Families.SingleBlock

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicBridge
open Core Core.Families Core.Families.Nested CoreSoundness
open ConLeche (ConstantInfo)

/-- Precisely the published interface, with no records for private members.
The checked install regenerates firing modes rather than trusting this stream. -/
def records (p : PublicBlock) (n : Names) : List ConstantInfo :=
  let b := p.original
  let ps := familyFormals b.numUniverses
  let rs := b.recFormals
  (b.members.map fun m => .indInfo (m.former.translate n ps) {}) ++
    (b.members.flatMap fun m => m.ctors.map fun c =>
      .ctorInfo (c.toConstant.translate n ps) b.numParams c.numFields (n.constant m.former.index)) ++
    (p.recursors.map fun r => .recInfo (r.constant.translate n rs) (p.recPrefix+r.numIndices)
      p.recPrefix false (r.rules.map fun row =>
        ⟨n.constant row.ctor,row.numFields,.plain,term (declarationNames n rs) id row.rhs⟩))

end VLean.FamilySoundness.NestedPublicBridge
