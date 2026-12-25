import Proof.EndToEnd.Readback.Reserved.PointRows

/-! Route the protected point checks by the address of the live declaration.
The family and quotient pins have distinct address headers. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl J0 K K.History Core.Admission
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open private path613 path615 path617 path668 path669 path7030 path2996 path3203 path3237
  path3071 path8721 path8724 path8728 path8732 from Proof.EndToEnd.Readback.Pins.Address

local instance : NeZero K.Slot.Reserved.pinCount := ⟨by decide⟩

def pointPins : List Index := [6,8,13,14,15,16,17,18,19,20,21,22,23,24,25,26,31]

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Core.Families.Context} {q : Core.Admission.Point}

private theorem other_tag {d : J0.Digest} {t : F} {xs : J0.Digest} {ys : List J0.Digest}
    (path : blocks log d = (t :: xs) :: ys) (ne : t = 54 ∨ t = 56)
    (good : ¬Bad log) (bound : K.Point.Binding log (Judgment.references log ids.slot) d q) :
    False := by
  obtain ⟨_, _, _, _, opened, _⟩ := bound.fields
  rw [blocks_of_absorb good opened] at path
  have eq := (List.cons.inj (List.cons.inj path).1).1
  have diff : ∀ v, K.Point.tag v ≠ 54 ∧ K.Point.tag v ≠ 56 := by
    intro v
    cases v <;> simp only [K.Point.tag] <;> decide
  exact ne.elim (fun h => (diff _).1 (eq.trans h)) (fun h => (diff _).2 (eq.trans h))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem cases_point (setup : K.History.Setup params log) (i : Index)
    (bound : K.Point.Binding log (Judgment.references log ids.slot) (addressPin params i) q) :
    i ∈ pointPins ∨ i ∈ wrappers ∨ i = 33 := by
  obtain ⟨arena, replay⟩ := setup.replay
  rw [(pinDigests_of_replay replay i.isLt).2] at bound
  fin_cases i <;> first | decide | exfalso
  · exact other_tag (path613 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path615 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path617 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path668 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path669 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path7030 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path2996 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path3203 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path3237 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path3071 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path8721 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path8724 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path8728 replay setup.good) (by decide) setup.good bound
  · exact other_tag (path8732 replay setup.good) (by decide) setup.good bound

/-- The declarations whose checks compare the rendered records against the
arithmetic and literal definitions or the quotient soundness axiom. -/
def PointChecks (params : Array F) (log : J0.Log) (ids : Assignment) : Prop :=
  ∀ {ds Γ q} {i : Index}, i ∈ pointPins → Admitted ids log ds Γ →
    K.Point.Binding log (Judgment.references log ids.slot) (addressPin params i) q →
    q.name = label i → History.Batch.TypedPoint Γ q →
    Reserved.pointMatches (canonical ds) q = true

def AutoCheck (params : Array F) (log : J0.Log) (ids : Assignment) : Prop :=
  ∀ {ds Γ q}, Admitted ids log ds Γ →
    K.Point.Binding log (Judgment.references log ids.slot) (addressPin params 33) q →
    q.name = label (33 : Index) → History.Batch.TypedPoint Γ q →
    Reserved.autoParamMatches (nestedBlocks ds) q = true

theorem point_policy (layout : Layout key) (setup : K.History.Setup params log)
    (checks : History.Batch.PackageChecks key) (named : Named params ids)
    (retain : Retains key params ids log) (b : History.Batch key params log)
    (backed : History.Batch.Backing key params log b.events)
    (points : PointChecks params log ids) (auto : AutoCheck params log ids) : b.PointPolicy ids := by
  intro ds Γ route a r out mem live selected ok imports before packages q fresh locked
  have typed := b.typed_point ids layout setup checks named retain backed mem live selected ok
    imports before packages fresh
  have name : q.name = ids.name (ids.slot (route.entry params r).address) := by
    simp only [q, K.Point.Reading.point, K.Point.Reading.axiomPoint, K.Point.Reading.definitionPoint,
      K.Point.Reading.theoremDecl]
    split <;> first | rfl | split <;> rfl
  have binding : K.Point.Binding log (Judgment.references log ids.slot)
      (route.entry params r).address q :=
    K.Point.binding_of_row layout.points b.evaluated layout.terms layout.addresses
      b.logged (b.store ids layout setup) mem live selected _
  obtain ⟨i, pin⟩ := named.protected.mp (name ▸ locked)
  rw [pin] at binding name
  rcases cases_point setup i binding with ordinary | wrapper | rfl
  · rw [Reserved.pointMatchesWithAutoParam, points ordinary ok binding (name.trans (named i)) typed,
        Bool.true_or]
  · exact wrapper_matches setup named wrapper binding name
  · rw [Reserved.pointMatchesWithAutoParam, auto ok binding (name.trans (named (33 : Index))) typed,
        Bool.or_true]

end VLean.EndToEnd.Pins
