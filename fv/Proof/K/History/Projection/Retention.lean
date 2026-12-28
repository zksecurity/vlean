import Proof.K.History.Projection
import Proof.K.History.Evidence.Retention

/-! A projected history keeps the evidence for every family it still
contains. For a point the proof may change, but its recorded address
and any published body stay the same. -/
set_option autoImplicit false
namespace VLean.K
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open History (Retains Admitted Assignment)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {q : Core.Admission.Point} {a : J0.Digest}

theorem Projection.ordinary (inc : Projection ds kept) {B} (mem : Declaration.family B ∈ kept) :
    Declaration.family B ∈ ds := by
  obtain ⟨_, old, replay⟩ := inc _ mem
  cases replay
  exact old

theorem Projection.nested (inc : Projection ds kept) {p} (mem : Declaration.nested p ∈ kept) :
    Declaration.nested p ∈ ds := by
  obtain ⟨_, old, replay⟩ := inc _ mem
  cases replay
  exact old

theorem Projection.admitted (inc : Projection ds kept) (full : Admitted ids log ds Γ)
    (retain : Retains key params ids log) (small : Admits kept Δ) :
    Admitted ids log kept Δ := by
  refine ⟨small,full.recorded.project inc,(retain _ _).mpr ?_⟩
  obtain ⟨ev,fields,rules,places⟩ := (retain _ _).mp full.invariant
  refine ⟨⟨fun h => ev.ordinary (inc.ordinary h), fun h => ev.nested (inc.nested h)⟩,
    ⟨fun h => fields.ordinary (inc.ordinary h), fun h => fields.nested (inc.nested h)⟩, ?_, ?_⟩
  · intro d mem
    obtain ⟨_, old, replay⟩ := inc d mem
    cases replay with
    | same => exact rules _ old
    | proof => exact trivial
  · intro d mem
    obtain ⟨_, old, replay⟩ := inc d mem
    cases replay with
    | same => exact places _ old
    | proof => exact trivial

private theorem point_replay {p : Core.Admission.Point} (index : p.index = q.index)
    (name : p.name = q.name) (arity : p.universes = q.universes) (type : p.type = q.type)
    (kind : p.value.kind = q.value.kind) (bodies : Point.bodies p.value = Point.bodies q.value) :
    Replay (.point p) (.point q) := by
  obtain ⟨_,_,_,_,v⟩ := p
  obtain ⟨_,_,_,_,w⟩ := q
  dsimp only at *
  subst_vars
  cases v <;> cases w <;> simp [PointValue.kind, Point.bodies] at kind bodies
  all_goals subst_vars
  all_goals first | exact .same _ | exact .proof

theorem Projection.point (inc : Projection ds kept) (full : Admitted ids log ds Γ)
    (good : ¬J0.Bad log) (binding : Point.Binding log (Judgment.references log ids.slot) a q)
    (name : ids.name q.index = q.name) (old : ¬Fresh Γ q.index) :
    Projection ds (.point q :: kept) := by
  obtain ⟨p, mem, _, index, arity, type, kind, _, bodies⟩ :=
    full.recorded.reuse full.reaches ids.distinct good binding old
  have named : ids.name p.index = p.name :=
    full.recorded.named (List.mem_flatMap.mpr ⟨.point p,mem,List.mem_singleton_self _⟩)
  intro d h
  rcases List.mem_cons.mp h with rfl | prior
  · exact ⟨_,mem,point_replay index (named.symm.trans ((congrArg ids.name index).trans name))
      arity type kind bodies⟩
  · exact inc d prior

end VLean.K
