import Proof.K.History.Batch
import Proof.K.Slot.PointNames.Local
import Proof.K.Point.Active

/-! The package address behind a slot of a family member. A slot of kind 4, 5
or 6 with a nonzero rank is published by a row of the same batch. This row
reads the slot, so its route has the role of the kind, and it computes the
slot's address, which therefore opens to the tag 54 and this role. Nothing
here depends on the multiplicity of an export. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions ExportCore
open private point_routes from Proof.K.Point.Opening
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}

/-- The slot record's kind determines the role in the slot's address. -/
theorem role_of_slot (layout : Layout key) (setup : Setup params log)
    (ids : Assignment) {id kind arity ty value hasValue ax last role : F} {tail : List F}
    (read : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (family : role ∈ ([0, 1, 2] : List F)) (kindAt : kind = 4 + role) (staged : last ≠ 0) :
    Point.PackageMember log (Judgment.references log ids.slot) ((b.localReader ids).slot id) 54 role := by
  subst kindAt
  obtain ⟨_, replay⟩ := setup.replay
  have batch := b.evaluated
  have owner := Slot.owner_of_request batch layout.judgments.declarations.owner read
  obtain ⟨zero, _⟩ | ⟨_, req⟩ := owner.origin
  · exact (staged zero).elim
  obtain ⟨route, a, r, out, source⟩ :=
    Slot.source_of_request batch layout.judgments.declarations.sources (.inl rfl) req
  have active := source.active
  have routing := Judgment.Routing.of_batch batch layout.points.judgments layout.points.ranks
  rcases cases_of_listed active.listed with fact | single | quot | grouped
  · exact (not_fact source.listed fact).elim
  · obtain ⟨_, _, _, _, _, other, value, _⟩ :=
      (Point.slot_fields layout.points batch source.member active single).record
    rw [source.slot] at other
    have eq := (List.cons.inj (Slot.PointNames.slot_agrees batch read other)).1
    rw [value] at eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single family
    rcases single with e | e | e | e <;> rw [e] at eq <;>
      rcases family with rfl | rfl | rfl <;> exact absurd eq (by decide)
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    have prem := Point.Quotient.premises_of_provider layout.quotientRows
      (Bool.and_eq_true_iff.mp layout.judgments.constants).2 batch routing source.member active
    have actual := prem.own
    have index : cell r.cur 19 = id := source.slot
    rw [index] at actual
    have eq := (List.cons.inj (Slot.PointNames.slot_agrees batch read actual)).1
    rw [prem.ownKind] at eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at family
    rcases family with rfl | rfl | rfl <;> fin_cases i <;> exact absurd eq (by decide)
  · obtain ⟨tail, payload, opened⟩ :=
      Slot.Kind.grouped_address_opening layout.grouped source.member active grouped replay b.logged
    have sent := read
    rw [← source.slot] at sent
    have eq : role = Slot.Kind.groupedRole route := add_left_cancel
      (Slot.Kind.grouped_slot_kind batch layout.groupedSlots source.member active grouped sent)
    refine ⟨_, congrArg ids.slot (source.address batch replay), tail, [payload], ?_⟩
    rw [eq]
    exact opened

end VLean.K.History.Direct

#print axioms VLean.K.History.Direct.role_of_slot
