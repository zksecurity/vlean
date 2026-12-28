import Proof.EndToEnd.Readback.Wrappers.Definitions
import Proof.EndToEnd.Readback.Assignment
import Proof.K.History.Tables
import Spec.TermAdmission.Admitted

/-! Authentication of the reserved points `optParam`, `outParam`,
`semiOutParam` and `eagerReduce`.

A point bound to one of the four pinned addresses has the arity, the type and
the body that the setup transcript commits to. These are the ones of the
reserved record of its name, so the reserved check of
`K.History.Batch.Authorizes.fresh` accepts the point after any history. The
four terms mention no constant, so the history itself plays no role. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K Core.Admission
open K.History (Assignment)
open K.Slot.Reserved (addressPin)
open K.Point (Binding)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {q : Point} {ds : List Declaration}

/-- The indices of the four wrappers among the reserved declarations. -/
def wrappers : List Index := [eagerReduceIndex, optParamIndex, outParamIndex, semiOutParamIndex]

theorem wrapper_labels : wrappers.map label =
    [.str .anonymous "eagerReduce", .str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam"] := by decide

private theorem matches_of_label {slot : J0.Digest → Nat} (replay : ExportCore.SetupReplay arena params log)
    (good : ¬J0.Bad log) {i : Index} (wrapper : i ∈ wrappers)
    (binding : Binding log (Judgment.references log slot) (addressPin params i) q)
    (name : q.name = label i) (h : Reserved.History) : Reserved.pointMatches h q = true := by
  obtain ⟨index, n, universes, type, value⟩ := q
  simp only [wrappers, List.mem_cons, List.not_mem_nil, or_false] at wrapper
  rcases wrapper with rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := eagerReduce_definition replay good binding
    cases name; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := optParam_definition replay good binding
    cases name; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := outParam_definition replay good binding
    cases name; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := semiOutParam_definition replay good binding
    cases name; rfl

/-- **A point bound to the pinned address of one of the four wrappers passes
the reserved check**, when it carries the name that the history gives to this
address. -/
theorem wrapper_matches (setup : K.History.Setup params log) (named : Named params ids)
    {i : Index} (wrapper : i ∈ wrappers)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params i) q)
    (name : q.name = ids.name (ids.slot (addressPin params i))) :
    Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true := by
  obtain ⟨_, replay⟩ := setup.replay
  rw [Reserved.pointMatchesWithAutoParam,
    matches_of_label replay setup.good wrapper binding (name.trans (named i)), Bool.true_or]

/-- The same for an arbitrary address: a wrapper name occurs only at its pin. -/
theorem wrapper_matches_of_name (setup : K.History.Setup params log) (named : Named params ids)
    {address : J0.Digest} (binding : Binding log (Judgment.references log ids.slot) address q)
    (name : q.name = ids.name (ids.slot address)) (wrapper : q.name ∈ wrappers.map label) :
    Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true := by
  obtain ⟨i, mem, eq⟩ := List.mem_map.mp wrapper
  obtain rfl := named.at_label.mp (name.symm.trans eq.symm)
  exact wrapper_matches setup named mem binding name

/-- The reserved part of `K.History.Batch.Authorizes.fresh` at the rows that
publish one of the four wrappers. -/
theorem wrapper_authentic {key : OracleCircuit} (layout : K.History.Layout key)
    (setup : K.History.Setup params log) (named : Named params ids)
    (b : K.History.Batch key params log) {route : ExportCore.Route} {a : Air} {r : Frame}
    {out : List Event} (member : a ∈ key.circuit.airs)
    (active : ExportCore.ActiveRow route a params r out b.events)
    (point : route.air ∈ [201,202,203,204]) :
    let q := (b.reading ids).point route.air r (ids.name (ids.slot (route.entry params r).address))
    q.name ∈ wrappers.map label →
      Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true := by
  intro q wrapper
  have name : q.name = ids.name (ids.slot (route.entry params r).address) := by
    simp only [q, K.Point.Reading.point, K.Point.Reading.axiomPoint, K.Point.Reading.definitionPoint,
      K.Point.Reading.theoremDecl]
    split <;> first | rfl | split <;> rfl
  exact wrapper_matches_of_name setup named (K.Point.binding_of_row layout.points b.evaluated
    layout.terms layout.addresses b.logged (b.store ids layout setup) member active point _) name wrapper

end VLean.EndToEnd.Pins
