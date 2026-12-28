import Proof.EndToEnd.Selection.Batch

/-! A producer checks exported judgments again at the later history.
Every implicit address it needs is still in the later selection. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.Judgment

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Δ : Context} {b : Batch key params log}
  {core : J0.Digest} {bound : List J0.Digest}

theorem ready_export {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F}
    {route : K.ExportCore.Route} (env : SelectionSetup key params log ids)
    (logged : K.AxiomSets.SetupLogged params log) (backing : Batch.Backing key params log b.events)
    (member : a ∈ key.circuit.airs)
    (provider : K.ExportCore.ProviderRow route a params r out b.events bus index core)
    (served : Serves ids log ds core) (imports : Supplies ids log ds b.events)
    (inputs : Inputs ids log ds kept b.events)
    (early : b.Earlier ids ds (2 ^ 28)) (packages : b.Members ids ds (2 ^ 28))
    (small : Admits kept Δ) (past : Available b ids bound Δ (2 ^ 28)) :
    Ready ids log ds kept core := by
  intro later Ξ inc ok more Θ sub selected allow visible target ag
  by_cases fact : route.air ∈ [37,39,41,43,45]

  · have stages := env.rules.packages.nested
    have conditions := (rules (b := b) env backing).1
    have next : Supplies ids log later b.events := imports.extend inc
    have points : b.Earlier ids later (2 ^ 28) := early.weaken inc
    have members : b.Members ids later (2 ^ 28) := Batch.Members.extend b packages inc
    obtain ⟨arity,tables⟩ := conditions.pending ok next
    have reads := b.reads_before ids env.layout env.setup ok tables
    have permitted := eligible_of_allows env visible .full (past.extend small selected.reaches sub) logged
    have rows := b.below_masked ids env.layout env.setup ok next points
      (b.stable_of_members stages.members .full packages inc ok) reads permitted
      (inputs inc ok sub selected visible reads.agreement)
    let tmp := temporary Ξ ids params log arity
    have closed := mask_closed (Γ := tmp) allow (temporary.closed (closed_of_admits ok.reaches))
    have same : Agrees (masked tmp allow) (masked target allow) :=
      mask_agrees (Γ := tmp) (Δ := target) _ (agree_after_temporary ag)
    exact b.fact ids env.layout env.setup member provider fact closed same
      (b.typed_at_end (Γ := Ξ) env.layout env.setup stages.arities ok next points members) rows
  · exact ready_declaration (b := b) env member provider fact served inc ok sub selected visible ag

end VLean.EndToEnd.Selection
