import Proof.EndToEnd.ScheduledHistory
import Proof.EndToEnd.Readback.Permissions.Point
import Proof.K.History.Projection.Retention
import Proof.K.AxiomSets.Theorem

/-! Admission in the history selected for the consumer. The history may
omit declarations and choose a different proof of a shared theorem. The
reserved check and the standard axiom rule both use the selected prefix. -/
set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core Core.Admission TermAdmission
open Core.Families (Context)
open K.History ReservedNames

structure Selection (ds kept : List Declaration) (Δ : Context) : Prop where
  projection : K.Projection ds kept
  admitted : Admits kept Δ
  standard : StandardAxiomsOnly kept

structure SelectionSetup (key : OracleCircuit) (params : Array F) (log : J0.Log)
    (ids : Assignment) : Prop where
  layout : Layout key
  setup : K.History.Setup params log
  rules : HistoryRules key params log ids
  permissions : PermissionNames log ids
  names : ∃ arena, K.ExportCore.SetupReplay arena params log ∧ Extended arena log ids

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {q : Point} {a : J0.Digest} {claim : Claim}

theorem Selection.empty (ds : List Declaration) : Selection ds [] Core.Admission.empty :=
  ⟨K.Projection.of_subset (List.nil_subset _), .empty, by simp [StandardAxiomsOnly]⟩

theorem Selection.extend {later} (selected : Selection ds kept Δ) (inc : List.IsSuffix ds later) :
    Selection later kept Δ := by
  refine ⟨?_, selected.admitted, selected.standard⟩
  intro d h
  obtain ⟨old, mem, rep⟩ := selected.projection d h
  exact ⟨old, inc.subset mem, rep⟩

theorem SelectionSetup.point_authentic (env : SelectionSetup key params log ids)
    (small : Admitted ids log kept Δ)
    (binding : K.Point.Binding log (K.Judgment.references log ids.slot) a q)
    (label : ids.name q.index = q.name) (typed : Batch.TypedPoint Δ q)
    (locked : q.name ∈ Reserved.protectedNames) :
    Reserved.pointMatchesWithAutoParam (nestedBlocks kept) (canonical kept) q = true := by
  obtain ⟨_,replay,ext⟩ := env.names
  have name : q.name = ids.name (ids.slot a) := label.symm.trans (congrArg ids.name binding.index)
  have named := env.rules.named
  obtain ⟨i, pin⟩ := named.protected.mp (name ▸ locked)
  rw [pin] at binding name
  rcases Pins.cases_point env.setup i binding with ordinary | wrapper | rfl
  · have policy := Catalog.policy_of_setup replay env.layout env.setup env.rules.packages ext
    have checks : Pins.PointChecks params log ids := policy.point_checks replay env.setup.good ext.1 env.rules.retain
    rw [Reserved.pointMatchesWithAutoParam, checks ordinary small binding (name.trans (named i)) typed,
        Bool.true_or]
  · exact Pins.wrapper_matches env.setup named wrapper binding name
  · exact Pins.autoParam_authentic replay env.layout env.setup env.rules.packages env.rules.retain
      ext.1.basic ext.2.1 small binding (name.trans (named Pins.autoParamIndex)) typed.type

theorem Selection.point (selected : Selection ds kept Δ) (env : SelectionSetup key params log ids)
    (full : Admitted ids log ds Γ)
    (binding : K.Point.Binding log (K.Judgment.references log ids.slot) a q)
    (label : ids.name q.index = q.name) (old : ¬Fresh Γ q.index)
    (fresh : Fresh Δ q.index) (checked : K.AxiomSets.PointChecked Δ q)
    (allowed : q.value = .axiomDecl → K.AxiomSets.Permitted log claim a) :
    Selection ds (.point q :: kept) (publishPoint Δ q) := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  have typed := Batch.TypedPoint.of_step (checked.step (auth := fun _ => True) fresh trivial)
  have auth := env.point_authentic small binding label typed
  have names := small.recorded.newNames selected.admitted ids.labels label fresh
  refine ⟨selected.projection.point full env.setup.good binding label old,
    .point selected.admitted names (checked.step fresh auth), ?_⟩
  intro later p prior eq ax
  cases later with
  | nil =>
    obtain ⟨same,rfl⟩ := List.cons.inj eq
    cases same
    obtain ⟨_,replay,ext⟩ := env.names
    exact Permissions.standard_of_permitted replay env.layout env.setup env.rules.packages
      ext.1.basic env.permissions env.rules.linked env.rules.named env.rules.retain small
      (allowed ax) binding label.symm typed.type
  | cons d later => exact selected.standard later p prior (List.cons.inj eq).2 ax

end VLean.EndToEnd
