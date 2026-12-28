import Proof.K.Ranks
import Proof.K.JudgmentRouting

/-! Convert a routed provider into the individual interaction needed by
the rank proof, retaining both the message and the actual frame. -/

set_option autoImplicit false
namespace VLean.K
open Swirl

theorem JudgmentRouting.HasProvider.matched {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {message : List F}
    (h : JudgmentRouting.HasProvider key params pvs traces events bus message) :
    Ranks.MatchedProvider key params events bus message := by
  obtain ⟨route, a, trace, pv, j, out, provider⟩ := h
  obtain ⟨m, nz, no, eq⟩ := provider.received
  exact ⟨a, _, out, route.provider, m, List.mem_of_getElem? provider.airAt,
    List.mem_of_getElem? provider.register, provider.accepted, provider.included, eq, nz, no⟩

theorem Point.TheoremAdmissionProviders.matched {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {r : Frame} {events : List Event}
    (h : Point.TheoremAdmissionProviders key params pvs traces r events) :
    Ranks.TheoremAdmissionProviders key params r events := by
  refine ⟨h.typeCheck.matched, h.proofCheck.matched, ?_, ?_⟩
  · intro active
    rcases h.typeReduction with ⟨off, _⟩ | ⟨_, _, provider⟩
    · exact False.elim ((by decide : (0 : F) ≠ 1) (off.symm.trans active))
    · exact provider.matched
  · intro active
    rcases h.proofConversion with ⟨off, _⟩ | ⟨_, _, provider⟩
    · exact False.elim ((by decide : (0 : F) ≠ 1) (off.symm.trans active))
    · exact provider.matched

end VLean.K
