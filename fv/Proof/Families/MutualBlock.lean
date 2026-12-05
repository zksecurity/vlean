import Proof.Families.SingleBlock
import Proof.Families.MutualRecursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The declarations and interpretation telescopes of every member of
one block. Each recursor targets the member at the same position. -/
def mutualBlock (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) : ConLeche.BlockShape :=
  let ps := familyFormals b.numUniverses
  { members := b.members.zipIdx.map fun (m,i) =>
      let cv := m.former.translate n ps
      ⟨{ cv with type := normalized i },cv,m.numIndices,
        m.ctors.map (fun c => (c.toConstant.translate n ps,c.numFields))⟩
    recs := b.members.zipIdx.map fun (m,i) =>
      ⟨m.recursor.translate n b.recFormals,b.recPrefix,b.recPrefix+m.numIndices,i,m.ctors.map (blockRule b n),m.isK⟩
    nP := b.numParams
    elim := if b.large then motiveFormal else .anonymous
    resSort := result
    large := b.large
    isProp := result.isAlwaysZero }

theorem mutualBlock_memberAt (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (i : Fin b.members.length) :
    blkMem (mutualBlock b n normalized result) i =
      ⟨{ b.members[i].former.translate n (familyFormals b.numUniverses) with type := normalized i },
        b.members[i].former.translate n (familyFormals b.numUniverses),b.members[i].numIndices,
        b.members[i].ctors.map (fun c => (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields))⟩ := by
  simp [mutualBlock,blkMem,List.getD_eq_getElem?_getD]

theorem mutualBlock_ctorAt (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    blkCtor (mutualBlock b n normalized result) i j =
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses),b.members[i].ctors[j].numFields) := by
  rw [blkCtor,mutualBlock_memberAt b n normalized result i]
  simp [List.getD_eq_getElem?_getD]

theorem mutualBlock_recAt (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (i : Fin b.members.length) :
    (mutualBlock b n normalized result).recs[i.val]? = some
      ⟨b.members[i].recursor.translate n b.recFormals,b.recPrefix,b.recPrefix+b.members[i].numIndices,
        i,b.members[i].ctors.map (blockRule b n),b.members[i].isK⟩ := by
  simp [mutualBlock]

theorem mutualBlock_eta (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (i : Fin b.members.length) :
    (ConLeche.blockCapsAt (mutualBlock b n normalized result) i b.recursive).eta = b.members[i].eta b := by
  have atMember := mutualBlock_memberAt b n normalized result i
  change (mutualBlock b n normalized result).members.getD i default = _ at atMember
  unfold ConLeche.blockCapsAt
  rw [atMember]
  cases h : b.members[i].ctors with
  | nil => simp_all [Member.eta]
  | cons c cs => cases cs <;> simp_all [Member.eta]

end VLean.Core.Families
