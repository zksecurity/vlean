import Proof.K.JudgmentRouting.Routing
import Proof.K.Point.Admission

set_option autoImplicit false
namespace VLean.K.Point

open Swirl JudgmentRouting

/-- Provider rows for the judgment portion of a theorem admission.
Reduction and conversion require a provider exactly in the branch that
issues a bus request. -/
structure TheoremAdmissionProviders (key : OracleCircuit) (params : Array F)
    (pvs : List (Array F)) (traces : List (Option Trace)) (r : Frame) (events : List Event) :
    Prop where
  typeCheck : HasProvider key params pvs traces events 18 [cell r.cur 33, cell r.cur 1, cell r.cur 96]
  proofCheck : HasProvider key params pvs traces events 18 [cell r.cur 34, cell r.cur 10, cell r.cur 161]
  typeReduction : (cell r.cur 101 = 0 ∧ cell r.cur 1 = cell r.cur 61) ∨
    (cell r.cur 101 = 1 ∧ cell r.cur 1 ≠ cell r.cur 61 ∧
      HasProvider key params pvs traces events 20 [cell r.cur 1, cell r.cur 61, cell r.cur 102])
  proofConversion : (cell r.cur 166 = 0 ∧ cell r.cur 10 = cell r.cur 33) ∨
    (cell r.cur 166 = 1 ∧ cell r.cur 10 ≠ cell r.cur 33 ∧
      HasProvider key params pvs traces events 21 [cell r.cur 10, cell r.cur 33, 0, cell r.cur 167])

/-- Route the judgment requests of AIR 203 for the candidate K key. The
provider messages carry the original child ranks, and DefEq retains mode zero. -/
theorem TheoremAdmissionRequests.judgment_providers {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {r : Frame} {events boundary : List Event}
    (requests : TheoremAdmissionRequests r events)
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : JudgmentRouting.checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) :
    TheoremAdmissionProviders key params pvs traces r events := by
  have provider {bus : Nat} {message : List F} :=
    provider_of_request (bus := bus) (message := message)
      (Generated.decodeCheckedKernel_iff.mp decoded).1 checked evaluation balanced boundaryBus
  refine ⟨provider (.inl rfl) requests.typeCheck, provider (.inl rfl) requests.proofCheck, ?_, ?_⟩
  · rcases requests.typeReduction with skip | ⟨active, different, sent⟩
    · exact .inl skip
    · exact .inr ⟨active, different, provider (.inr (.inl rfl)) sent⟩
  · rcases requests.proofConversion with skip | ⟨active, different, sent⟩
    · exact .inl skip
    · exact .inr ⟨active, different, provider (.inr (.inr rfl)) sent⟩

#print axioms TheoremAdmissionRequests.judgment_providers

end VLean.K.Point

namespace VLean.K.ExportCore

open Swirl Point

/-- Route the judgment requests recovered from an accepted theorem export
provider on AIR 203. -/
theorem ProviderRow.theorem_admission_providers {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {r : Frame} {out events boundary : List Event}
    {bus : Nat} {occurrence : F} {core : J0.Digest}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (pointChecked : Point.checkInventory key = true)
    (judgmentsChecked : JudgmentRouting.checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (theoremAir : route.air = 203) :
    TheoremAdmissionProviders key params pvs traces r events :=
  (provider.theorem_admission_requests pointChecked airMem theoremAir).judgment_providers
    decoded judgmentsChecked evaluation balanced boundaryBus

#print axioms ProviderRow.theorem_admission_providers

end VLean.K.ExportCore
