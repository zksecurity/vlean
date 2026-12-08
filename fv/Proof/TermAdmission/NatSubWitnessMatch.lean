/- Nat.sub refers to the same exported match helper used by Nat.mul.
The separate witness history allocates its identical record at slot 40. -/
import Proof.TermAdmission.NatMulMatch
import Proof.TermAdmission.NatPredWitnessMatch

set_option autoImplicit false
namespace VLean.TermAdmission.NatSubMatch
open Core Core.Admission Core.Families

abbrev h1T := NatMulMatch.h1T
abbrev h2T := NatAddWitnessCases.MatchOne.h2T
abbrev matchType := NatMulMatch.matchType
def matchPoint : Point := NatMulMatch.pointAt 40

theorem matchStepFor {before : Context} (prior : List Declaration)
    (s : NatPredMatch.Slots before) (fresh : Fresh before 40) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  NatMulMatch.stepAt ⟨s.nat,s.cases,s.numerals,s.natAddr,s.support,s.zeroAddr,s.zeroElim⟩ fresh
    (fun h => ((by decide : matchPoint.name ∉ Reserved.protectedNames) h).elim)

theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 40 1 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatSubMatch
