/- The protected Nat.sub definition: the structural fold of Nat.sub._f on the second argument. -/
import Proof.TermAdmission.NatAddWitnessAdd

set_option autoImplicit false
namespace VLean.TermAdmission.NatSubPoint
open Core Core.Admission Core.Families
open NatAddPoint (addType helperType binaryBrecValue)

def subValue : Expr := binaryBrecValue 38
def subPoint : Point := ⟨39,ConLeche.natSubName,0,addType,.definition subValue⟩

theorem step {G : Context} (s : NatAddWitnessCases.NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType 38 0 helperType 0) {prior : List Declaration}
    (exactIdentity : Reserved.pointMatches (canonical prior) subPoint = true)
    (fresh : Fresh G subPoint.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G subPoint (publishPoint G subPoint) := by
  refine .admit fresh (fun _ => exactIdentity) ⟨rfl,rfl,by decide⟩ Core.Families.Example.Natural.L
    (NatAddPoint.formed s) ?_ ?_
  · intro w e
    have same : subValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddPoint.checkedBinaryBrec s brec helper,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatSubPoint
