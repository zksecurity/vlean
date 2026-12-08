import Spec.TermAdmission.Admitted
import Proof.TermAdmission.ReservedPointMatches

/-!
# Point steps authenticated by the ordinary records

`Admits.point` reads a point's authenticity through `pointMatchesWithAutoParam` over the preceding nested
blocks. A step proved against the ordinary records alone (`pointMatches`, the only reading before the
`autoParam` dispatch) is one of these: the extra disjunct is only an alternative way to match.
-/

set_option autoImplicit false
namespace VLean.Core.Admission
open VLean.TermAdmission

/-- A point step authenticated by the ordinary records of the history is authenticated at the dispatcher. -/
theorem PointStep.dispatch {prior : List Declaration} {before after : Families.Context} {d : Point}
    (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical prior) p = true) before d after) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true) before d after := by
  cases step with
  | admit fresh authentic closed u formation body prop =>
    exact .admit fresh (fun h => ReservedPointMatches.of_old (authentic h)) closed u formation body prop

/-- A point step at the dispatcher, for a point not named `autoParam`, is authenticated by the ordinary
records alone. -/
theorem PointStep.nonAuto {prior : List Declaration} {before after : Families.Context} {d : Point}
    (name : d.name ≠ Reserved.autoParamName)
    (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true) before d after) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical prior) p = true) before d after := by
  cases step with
  | admit fresh authentic closed u formation body prop =>
    exact .admit fresh (fun h => ReservedPointMatches.old_of_non_auto name (authentic h))
      closed u formation body prop

end VLean.Core.Admission
