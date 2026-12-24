import Proof.K.History.Backing
import Proof.K.History.Available

/-! Serve a checked export to all later consumers. We replay the rank
induction for an exported judgment in the later context. A published
declaration instead carries a stable type and, for a definition, value. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl EndToEnd Core.Admission
open Core.Families (Context)
open ExportCore (Route ActiveRow ProviderRow)
open J0.Encoding (logOf)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {bus : Nat} {index : F} {core : J0.Digest}

namespace Batch
variable (b : Batch key params log)

/-- For a judgment use every rank of the batch. The interpretation stays
valid after a change of context because every earlier import is still
available there and the rows can be interpreted again. -/
theorem judgment (layout : Layout key) (setup : Setup params log)
    (checks : MemberChecks key) (arities : Slot.checkImportArities key = true)
    (conditions : b.Conditions ids) (install : b.Install ids) (metadata : b.FinalTables ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [37,39,41,43,45]) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ Serves ids log later core := by
  obtain ⟨past, ctx, grows, current, before⟩ :=
    b.earlier ids (limit := 2 ^ 28) layout setup conditions (b.packages_of_install checks install) ok imports
  obtain ⟨later, Δ, inc, valid, members⟩ :=
    install .full current (imports.extend grows) before
  refine ⟨later, Δ, grows.trans inc, valid, ?_⟩
  intro final ctx' more run target ag
  have early : b.Earlier ids final (2 ^ 28) := before.weaken (inc.trans more)
  have supplied : Supplies ids log final b.events := imports.extend (grows.trans (inc.trans more))
  have complete : b.Members ids final (2 ^ 28) := Members.extend b members more
  have observations := b.reads_at_end layout setup arities run supplied early complete
    (metadata run supplied early complete)
  have rows := b.below ids layout setup run supplied early
    (b.stable_of_members checks .full members more run) observations
  exact b.fact ids layout setup member provider selected run ag
    (b.typed_at_end layout setup arities run supplied early complete) rows

/-- Publish an ordinary declaration at its actual rank, or reuse the
one already present at the same address. -/
theorem point (layout : Layout key) (setup : Setup params log)
    (conditions : b.Conditions ids) (install : b.Packages ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [201,202,203,204]) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ Serves ids log later core := by
  have cut : b.Cut (Point.rank route.air r).val := .point member provider.active selected
  obtain ⟨past, ctx, grows, current, before, stable⟩ :=
    b.prepare ids layout setup conditions install ok imports cut
  have blocks : b.Blocks ids ctx (Point.rank route.air r).val := stable (List.suffix_refl _) current
  have fresh := conditions.fresh member provider.active selected current
    (imports.extend grows) before blocks
  obtain ⟨later, Δ, choice, history, record, _, semantic⟩ :=
    Point.Recorded.transport current.reaches current.recorded ids.distinct ids.labels setup.good
      layout.points b.evaluated layout.terms layout.addresses b.logged (b.store ids layout setup)
      member provider selected rfl (fun unused =>
        ⟨(fresh unused).1, b.judgments_before ids layout setup current
          (imports.extend grows) before blocks (fresh unused).2.2⟩)
  have update : List.IsSuffix past later ∧ ids.keep later Δ := by
    rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl, unused⟩
    · exact ⟨List.suffix_refl _, current.invariant⟩
    · exact ⟨List.suffix_cons _ _, (fresh unused).2.1⟩
  refine ⟨later, Δ, grows.trans update.1, ⟨history, record, update.2⟩, ?_⟩
  intro final ctx inc run target ag
  obtain ⟨_, replay⟩ := setup.replay
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  refine ⟨_, provider.core_hash seed b.logged,
    declaration_agrees layout setup member provider.active b.logged ?_ run ag
      (semantic run.reaches inc.subset)⟩
  simp at selected ⊢
  omega

/-- Remaining export providers belong to quotient and inductive packages. -/
def PackageExports (ids : Assignment) : Prop :=
  ∀ {ds Γ route a r out bus index core}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    a ∈ key.circuit.airs → ProviderRow route a params r out b.events bus index core →
    route.air ∈ [211,212,213,214,242] →
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ Serves ids log later core

end Batch

private theorem cases_of_listed (listed : route ∈ ExportCore.routes) :
    route.air ∈ [37,39,41,43,45] ∨ route.air ∈ [201,202,203,204] ∨
      route.air ∈ [211,212,213,214,242] := by
  have all : ExportCore.routes.all (fun r => decide (r.air ∈ [37,39,41,43,45] ∨
    r.air ∈ [201,202,203,204] ∨ r.air ∈ [211,212,213,214,242])) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all route listed)

/-- Cover every provider of the two export buses. Only normalized local
rows and their logged calls are passed to the rule interpretation. -/
theorem batchStep {p : Equiv.Perm Block} {seen : Finset Block}
    (layout : Layout key) (setup : Setup params (logOf p seen))
    (checks : MemberChecks key) (arities : Slot.checkImportArities key = true)
    (rules : ∀ b : Batch key params (logOf p seen),
      Batch.Backing key params (logOf p seen) b.events →
      b.Conditions ids ∧ b.Install ids ∧ b.FinalTables ids ∧ b.PackageExports ids) :
    BatchStep key params p seen ids := by
  intro ds Γ w imports exports events trace core route air r out bus index
    prior ok batch order earlier inputs _ member provider
  obtain ⟨_, replay⟩ := setup.replay
  have sources := order.producers_of_imports layout.keys layout.stores
    (.of_replay ExportCore.layout_checked replay) batch earlier
  let b : Batch key params (logOf p seen) :=
    ⟨w, events, batch.expressionBatch layout.keys layout.stores, batch.logged, sources⟩
  obtain ⟨conditions, install, metadata, packages⟩ :=
    rules b (Batch.backing_of_schedule layout setup batch order earlier)
  rcases cases_of_listed provider.listed with fact | point | package
  · exact b.judgment layout setup checks arities conditions install metadata ok inputs member provider fact
  · exact b.point layout setup conditions (b.packages_of_install checks install) ok inputs member provider point
  · exact packages ok inputs member provider package

end VLean.K.History
