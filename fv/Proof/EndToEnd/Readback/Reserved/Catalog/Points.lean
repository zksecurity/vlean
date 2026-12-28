import Proof.EndToEnd.Readback.Reserved.Assignment
import Proof.EndToEnd.Readback.Reserved.Catalog.History
import Proof.EndToEnd.Readback.Reserved.Catalog.Transfer
import Proof.EndToEnd.Readback.Reserved.Points
import Proof.EndToEnd.Readback.Reserved.Routing

/-! Authenticate ordinary point dependencies at their assigned addresses, and
then use the earlier history to interpret all references in their records. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K Core.Admission TermAdmission
open K.History (Assignment Admitted Retains)
open K.History.Batch (TypedPoint)
open ReservedPoints (closure)
open private point_facts from Proof.EndToEnd.Readback.Reserved.Points

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {ds : List Declaration} {Γ : Core.Families.Context}

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem Named.all (names : Named arena log ids) {i : Nat} {n : ConLeche.Name}
    (mem : (i,n) ∈ dependencies ++ extra ++ recursors) :
    ids.name (ids.slot (arena i).toList) = n := by
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_append.mp left with mem|mem
    · exact names.basic i n mem
    · exact names.added i n mem
  · exact names.recs i n right

private theorem closure_included :
    closure.all (fun e => (dependencies ++ extra ++ recursors).contains e) = true := by
  decide +kernel

theorem Named.closure_labels (names : Named arena log ids) : ReservedPoints.Labels arena ids :=
  fun _ _ h => names.all (List.contains_iff_mem.mp (List.all_eq_true.mp closure_included _ h))

private theorem nodes_included : pointNodes.all (fun i => (closure.map Prod.fst).contains i) = true :=
  by decide +kernel

theorem dependency_point (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (names : Named arena log ids) (old : Admitted ids log ds Γ) (covered : Covered ds)
    {q : Core.Admission.Point} {n : Nat}
    (binding : K.Point.Binding log (Judgment.references log ids.slot) (arena n).toList q)
    (label : ids.name q.index = q.name) (typed : TypedPoint Γ q) (node : n ∈ pointNodes) :
    Reserved.pointMatches (canonical ds) q = true := by
  obtain ⟨⟨_, name⟩, mem, rfl⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp nodes_included n node))
  have eq : q.name = name := label.symm.trans ((congrArg ids.name binding.index).trans
    (names.closure_labels _ _ mem))
  have checked := ReservedPoints.closure_entry mem
  rw [← eq] at checked
  obtain ⟨listed, matched⟩ := ReservedPoints.matches_of_entry replay good
    names.closure_labels checked binding
  exact covered.point old typed (matched _ (listed.mono (fun _ _ => rfl)))

theorem Policy.point_checks (policy : Policy key params log ids)
    (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (names : Named arena log ids) (retain : Retains key params ids log) :
    Pins.PointChecks params log ids := by
  intro ds Γ q i mem old binding eq typed
  have node : i ∈ ReservedPoints.points := by
    rw [show ReservedPoints.points = Pins.pointPins by rfl]
    exact mem
  obtain ⟨listed, matched⟩ := point_facts replay good names.basic node binding eq
  exact Covered.point (policy.covered retain old) old typed (matched _ (listed.mono (fun _ _ => rfl)))

end VLean.EndToEnd.ReservedNames.Catalog
