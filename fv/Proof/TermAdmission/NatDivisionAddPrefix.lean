/- The addition and subtraction dependency histories share their Nat.brecOn
   prefix. Relocate the two addition points so the real Bool family can
   keep its original four witness slots. -/
import Proof.TermAdmission.NatSubWitness

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivAddPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open NatSubWitness (subPrior subContext reachesSub)
open NatAddWitness (freshIndex freshName)

def helper : Point := { NatAddHelper.point with index := 49 }
def add : Point :=
  { NatAddPoint.addPoint with index := 50, value := .definition (NatAddPoint.binaryBrecValue 49) }

private abbrev helperPrior := .point helper :: subPrior
private abbrev helperContext := publishPoint subContext helper
abbrev addPrior := .point add :: helperPrior
abbrev addContext := publishPoint helperContext add

private theorem keepTail {i u t p} (h : NatAddWitness.brecContext.1.constType i u t p) :
    subContext.1.constType i u t p := by
  iterate 10 apply Or.inl
  exact h

private theorem afterSubFacts :
    NatAddGo.RecFacts subContext ∧ NatAddGo.BelowFacts subContext := by
  let r := NatSubWitness.subRecFacts
  let b := NatSubWitness.subBelowFacts
  exact ⟨(r.point NatSubHelper.point (by decide) (by decide)).point NatSubPoint.subPoint (by decide) (by decide),
    (b.point NatSubHelper.point (by decide)).point NatSubPoint.subPoint (by decide)⟩

private theorem support : NatAddHelper.Slots subContext :=
  let s := NatAddWitness.helperSlots
  ⟨afterSubFacts.1.nat,afterSubFacts.2.declared,keepTail s.matchTy,keepTail s.prodTy,keepTail s.mkTy,
    rfl,.inl s.parent,.inl s.fields,.inl s.ind⟩

private theorem reachesHelper : Admits helperPrior helperContext := by
  apply Admits.point reachesSub (freshName (by decide))
  refine .admit (freshIndex reachesSub (by decide)) (fun h => ((by decide : helper.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ L (NatAddHelper.formed support) ?_ (fun _ bad => nomatch bad)
  intro w h
  obtain rfl : NatAddHelper.helperValue = w := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddHelper.checkedBody support (NatAddWitness.helperBelowSucc afterSubFacts.1 afterSubFacts.2),.inl rfl⟩

theorem reachesAdd : Admits addPrior addContext := by
  have nat := support.nat.point helper
  have brecTy : helperContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inl (keepTail (.inr ⟨rfl,rfl,rfl⟩))
  apply Admits.point reachesHelper (freshName (by decide))
  refine .admit (freshIndex reachesHelper (by decide)) (fun _ => by decide)
    ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed nat) ?_ (fun _ bad => nomatch bad)
  intro w h
  obtain rfl : NatAddPoint.binaryBrecValue 49 = w := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddPoint.checkedBinaryBrec nat brecTy (.inr ⟨rfl,rfl,rfl⟩),.inl rfl⟩

theorem names :
    canonical addPrior 49 = some (ConLeche.natAddName.str "_f") ∧
    canonical addPrior 50 = some ConLeche.natAddName ∧
    canonical addPrior 39 = some ConLeche.natSubName := by decide

end VLean.TermAdmission.NatDivAddPrefix
