import Proof.EndToEnd.Selection.Nested.Funding
import Proof.EndToEnd.Selection.Nested.Paid
import Proof.EndToEnd.Selection.Nested.Replay
import Proof.EndToEnd.Selection.Packages

/-! Each nested literal read pays for the pin in the selected history
before the opening of the block. The certificate can therefore be replayed
with its original terms and rules. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl K.History

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {bound : List J0.Digest}

theorem nested_replay (env : SelectionSetup key params log ids)
    (logged : K.AxiomSets.SetupLogged params log) : NestedReplay key params log ids bound := by
  intro ds Ξ kept Δ p src full selected mem from_ past fresh terms
  obtain ⟨_, prior, Ω, inc, old, inputs, origin⟩ := from_
  cases origin with
  | @nested limit n j r H front row base cert rank facts =>
    have ready := past (.nested row base)
    have layout := env.layout
    have checks := env.rules.packages
    have view := checks.nested.certificate.formation.members.typing.view
    obtain ⟨types, rules⟩ := Nested.safe_of_requests (b := src) (ids := ids) (Δ := Δ)
      layout env.setup checks row base
      (fun _ sent => Nested.nat_paid env logged full selected inc front cert rank ready
        (Nested.nat_funded (b := src) layout view sent))
      (fun _ sent => Nested.string_paid env logged full selected inc front cert rank ready
        (Nested.string_funded (b := src) layout view sent))
    exact Nested.replay_of_safe env full selected mem fresh terms types rules

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.nested_replay
