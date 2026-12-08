/- The exact match and point steps used by the Nat.shiftLeft witness.
The reductions below use the ordinary and left-zero circuit rows. -/
import Proof.TermAdmission.NatShiftLeftWitnessHelper
import Proof.TermAdmission.NatAddWitnessAdd

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftWitness
open Core Core.Admission Core.Families
open Core.Arithmetic Core.Primitive
open Core.Recursive (baseFull)
open NaturalLiteral

def matchPoint : Point :=
  ⟨120,ConLeche.natShiftLeftName.str "match_1",1,NatMulMatch.matchType,.definition NatMulMatch.matchValue⟩

theorem matchStep {G : Context} {prior : List Declaration} (slots : NatMulMatch.Slots G)
    (fresh : Fresh G 120) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G matchPoint (publishPoint G matchPoint) := by
  obtain ⟨k,formed⟩ := NatMulMatch.matchFormed slots
  obtain ⟨inferred,check,conv⟩ := NatMulMatch.matchChecked slots
  refine .admit fresh (fun h => ((by decide : matchPoint.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : NatMulMatch.matchValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,inferred,check,conv⟩

def shiftPoint : Point :=
  ⟨122,ConLeche.natShiftLeftName,0,NatAddPoint.addType,.definition (NatAddPoint.binaryBrecValue 121)⟩

theorem shiftStep {G : Context} {prior : List Declaration} (slots : NatAddWitnessCases.NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType 121 0 NatAddPoint.helperType 0)
    (fresh : Fresh G 122) (matched : Reserved.pointMatches (canonical prior) shiftPoint = true) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G shiftPoint (publishPoint G shiftPoint) := by
  refine .admit fresh (fun _ => matched) ⟨rfl,rfl,by decide⟩ _ (NatAddPoint.formed slots) ?_
    (fun _ h => nomatch h)
  intro v h
  obtain rfl : NatAddPoint.binaryBrecValue 121 = v := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,NatAddPoint.checkedBinaryBrec slots brec helper,.inl rfl⟩

private abbrev absent : ReadFlags := ⟨false,false⟩
private theorem noSteps (G : Context) (l : Literal) :
    absent.steps (Core.Red G.1 G.2) l.expr l.expr l.expr := by
  intro bit hit
  cases bit <;> contradiction
private theorem noSkips (l : Literal) : absent.skips l.expr l.expr l.expr := by
  intro bit _
  cases bit <;> rfl

-- Three limbs prevent the ordinary shift row, whose shift count has
-- at most two limbs. The zero-left row does not read that bound.
private def longShift : Literal := ⟨[0,0,1],by decide⟩

theorem zeroRow (G : Context) :
    Core.Red (publishPoint G shiftPoint).1 (publishPoint G shiftPoint).2
      (app₂ 122 (.natLit 0) (.natLit (2^48))) (.natLit 0) := by
  let next := publishPoint G shiftPoint
  exact baseFull (.red_nat_shift_left_zero 122 0 shiftPoint.type zeroLiteral.expr longShift.expr
    zeroLiteral.expr longShift.expr zeroLiteral longShift zeroLiteral (by unfold natBounded; decide) rfl
    (.inr ⟨rfl,rfl,rfl⟩) absent absent (noSteps next _) (noSkips _)
    (noSteps next _) (noSkips _) rfl rfl ⟨rfl,rfl⟩)

private theorem oneShift : NatShift oneLiteral.digits twoLiteral.digits 0 1 false 2 := by
  have one : NatShift oneLiteral.digits twoLiteral.digits 0 1 false 1 :=
    .nat_shift_left 0 (by decide) (.nat_shift_nil (by decide) false)
      ⟨1,0,0,0,by decide,by decide,rfl,by decide,by decide,rfl,rfl⟩
  exact .nat_shift_left 1 (by decide) one
    ⟨0,0,1,0,by decide,by decide,rfl,by decide,by decide,rfl,rfl⟩

private theorem oneCount : ShiftCount 0 1 (digit oneLiteral.digits 0) (digit oneLiteral.digits 1) :=
  ⟨by decide,0,by decide,by decide,rfl,rfl⟩

theorem oneRow (G : Context) :
    Core.Red (publishPoint G shiftPoint).1 (publishPoint G shiftPoint).2
      (app₂ 122 (.natLit 1) (.natLit 1)) (.natLit 2) := by
  let next := publishPoint G shiftPoint
  exact baseFull (.red_nat_shift_left 122 0 shiftPoint.type oneLiteral.expr oneLiteral.expr
    oneLiteral.expr oneLiteral.expr oneLiteral oneLiteral twoLiteral boundedTwo rfl
    (.inr ⟨rfl,rfl,rfl⟩) absent absent (noSteps next _) (noSkips _)
    (noSteps next _) (noSkips _) 0 1 (by decide) (by decide) oneCount (by decide) (by decide)
    (by decide) (by decide) oneShift ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatShiftWitness
