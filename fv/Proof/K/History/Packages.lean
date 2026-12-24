import Proof.K.Point.Quotient
import Proof.K.History.Step
import Proof.K.Point.Quotient.Export

/-! The same package installation that justifies type premises at a
cut also justifies subsequent uses of any exported member. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission
open ExportCore (Route ProviderRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} (b : Batch key params log)

/-- The matched type request ensures the equality slot has already been published. -/
theorem quotient_inductive_slot (layout : Layout key) (setup : Setup params log)
    {Γ : Core.Families.Context} (ok : Admitted ids log ds Γ) :
    Point.Quotient.ReadsInductiveSlot Γ (b.localReader ids) b.w.traces b.events := by
  intro id u ty tail rank read typed
  exact (b.published_kind layout setup ok read ⟨_, _, _, typed⟩).2.2 rfl

theorem serve_quotient (layout : Layout key) (setup : Setup params log) (checks : MemberChecks key)
    {route : Route} {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F} {core : J0.Digest}
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (quotient : route.air = 211) (members : b.Members ids ds (2 ^ 28)) :
    Serves ids log ds core := by
  obtain ⟨_, replay⟩ := setup.replay
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  have ranks := (Bool.and_eq_true_iff.mp layout.judgments.constants).2
  obtain ⟨_, _, read, _⟩ := Point.Quotient.slot_of_provider checks.quotient
    layout.points.judgments layout.points.ranks ranks b.evaluated replay member provider quotient
  have declared := members member provider.active (List.mem_cons.mpr (.inl quotient))
    read (.inr ⟨rfl, _, _, _, provider⟩)
  intro later Δ inc ok target ag
  refine ⟨_, provider.core_hash seed b.logged, ?_⟩
  refine declaration_agrees layout setup member provider.active b.logged ?_ ok ag ?_
  · simp at quotient ⊢
    omega
  exact Point.Quotient.entryMeaning_of_provider checks.quotient layout.points.judgments
    layout.points.ranks ranks b.evaluated replay setup.good (b.store ids layout setup).external
    member provider quotient ((FamilySoundness.NestedPublicContextFold.admits_inv
      ok.reaches).1 _ (extend_declared declared inc).fact)

theorem exports_of_install (layout : Layout key) (setup : Setup params log)
    (checks : MemberChecks key) (functional : J0.Functional log)
    (conditions : b.Conditions ids) (install : b.Install ids) : b.PackageExports ids := by
  intro ds Γ route a r out bus index core ok imports member provider selected
  obtain ⟨past, ctx, grows, current, before⟩ :=
    b.earlier ids (limit := 2 ^ 28) layout setup conditions (b.packages_of_install checks install) ok imports
  obtain ⟨later, Δ, inc, valid, members⟩ :=
    install .full current (imports.extend grows) before
  refine ⟨later, Δ, grows.trans inc, valid, ?_⟩
  rcases List.mem_cons.mp selected with quot | grouped
  · exact b.serve_quotient layout setup checks member provider quot members
  · exact b.serve_grouped layout setup checks functional member provider grouped members

end VLean.K.History.Batch
