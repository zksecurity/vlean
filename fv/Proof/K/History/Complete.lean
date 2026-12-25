import Proof.K.History.Complete.Point
import Proof.K.History.Installation
import Proof.K.History.Packages

/-! Serve every export of a batch whose declarations are all in the history.
Unlike `batchStep`, the history is not extended. The declarations of a point or
package route are read from the history. A judgment is replayed at the last rank
in each later context. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission
open Core.Families (Context)
open ExportCore (Route ProviderRow)
open private cases_of_listed from Proof.K.History.Step

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log)
  {route : Route} {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F}
  {core : J0.Digest}

/-- A judgment proved in a complete history can be used in every later one. -/
theorem judgment_at_end (layout : Layout key) (setup : Setup params log)
    (checks : MemberChecks key) (arities : Slot.checkImportArities key = true)
    (conditions : b.Conditions ids) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [37,39,41,43,45]) : Serves ids log ds core := by
  intro later Δ inc run target ag
  have early : b.Earlier ids later (2 ^ 28) := before.weaken inc
  have supplied : Supplies ids log later b.events := imports.extend inc
  have complete : b.Members ids later (2 ^ 28) := Members.extend b members inc
  obtain ⟨_, pending⟩ := conditions.pending run supplied
  have rows := b.below_at_end ids layout setup arities run supplied early complete
    (b.stable_of_members checks .full members inc run) pending
  exact b.fact ids layout setup member provider selected (closed_of_admits run.reaches) ag
    (b.typed_at_end layout setup arities run supplied early complete) rows

set_option linter.unusedVariables false in
/-- A complete history serves every export of its batch. `Serves` already ranges
over the admitted extensions of `ds`, so the admission of `ds` itself is unused. -/
theorem serves_at_end (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (conditions : b.Conditions ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core) :
    Serves ids log ds core := by
  rcases cases_of_listed provider.listed with fact | point | package
  · exact b.judgment_at_end layout setup checks.nested.members checks.nested.arities conditions
      imports before members member provider fact
  · exact b.point_at_end layout setup checks.nested.members before member provider point
  · rcases List.mem_cons.mp package with quotient | grouped
    · exact b.serve_quotient layout setup checks.nested.members member provider quotient members
    · exact b.serve_grouped layout setup checks.nested.members setup.functional member provider
        grouped members

end VLean.K.History.Batch
