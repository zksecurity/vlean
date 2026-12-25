import Proof.K.History.Addresses

/-! The address of a point slot has a point tag.

`Batch.code_of_slot` reads the kind of a slot from its address. For a family
member or a quotient constant, it adds the coordinate in the header to four or
to seven. So the result could be a point kind for an arbitrary coordinate. The
rows that publish these addresses exclude that: a member has one of three
roles, and a quotient constant has one of four parts. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore
open Slot.Kind (tag packageKind groupedRole)
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : Log}
  {a : Air} {r : Frame} {route : Route} {out events : List Event}

private theorem row_code (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (compress : UnitCompressLogged log events) (decl : route.air ∉ [37,39,41,43,45]) :
    tag log (route.entry params r).address ∈ ([48,49,50,51] : List F) ∨
    packageKind log (route.entry params r).address ∉ ([0,1,2,3] : List F) := by
  obtain ⟨_, replay⟩ := setup.replay
  rcases cases_of_listed active.listed with fact | single | quot | block
  · exact (decl fact).elim
  · left
    rw [Slot.Kind.point_address_tag compress setup.good layout.addresses member active single]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with eq | eq | eq | eq <;> rw [eq] <;> decide
  · right
    obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    rw [Point.Quotient.entry_address, ← Point.Quotient.member_address replay]
    unfold Point.Quotient.memberPin Point.Quotient.formerPin
    rw [Slot.Kind.quotient_kind replay setup.good]
    fin_cases i <;> decide
  · right
    obtain ⟨_, _, address⟩ :=
      Slot.Kind.grouped_address_opening layout.grouped member active block replay compress
    rw [packageKind, tag, blocks_of_absorb setup.good address]
    have roles : routes.all (fun t => decide (t.air ∈ [212,213,214,242] →
        (4 + groupedRole t) ∉ ([0,1,2,3] : List F))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp roles route active.listed) block

namespace Batch
variable (b : Batch key params log) {id kind : F} {tail : List F}

/-- The address of a slot with a point kind has a point tag, for a slot that
the batch declares and for a slot that it imports. -/
theorem point_tag (layout : Layout key) (setup : Setup params log)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ b.events)
    (point : kind ∈ ([0,1,2,3] : List F)) :
    tag log (Address.read b.w.traces id) ∈ ([48,49,50,51] : List F) := by
  by_contra other
  have code := b.code_of_slot layout setup read
  rw [codeAt, ite_eq_right other] at code
  rw [← code] at point
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  obtain ⟨_, _, owner⟩ := Slot.Kind.owner b.evaluated inv.owner read
  obtain ⟨route, a, r, out, addr, _, origin⟩ :=
    owner.source b.evaluated inv.sources replay b.logged setup.good b.producers
  rw [addr] at other point code
  rcases origin with ⟨_, src, producer⟩ | ⟨_, src⟩
  · rcases Slot.Kind.import_kind b.evaluated layout.importKinds inv.interfaces b.logged setup.good
        (Slot.RecChain.recChain b.evaluated inv.chains b.logged) src read with
      ⟨small, info⟩ | ⟨i, pin, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, compress, member, provider, eq⟩ := producer
      rw [eq] at info other point
      refine (row_code layout setup member provider.active compress ?_).elim other (· point)
      intro fact
      have clash := Slot.Kind.fact_interface replay setup.good provider fact
      rw [info] at clash
      have : kind = 9 := add_right_cancel (b := (64 : F)) clash
      rw [this] at small
      exact absurd small (by decide)
    · rw [pin, Slot.Kind.quotient_kind replay setup.good] at point
      exact absurd point (by fin_cases i <;> decide)
  · exact (row_code layout setup src.member src.active b.logged (not_fact src.listed)).elim
      other (· point)

end Batch
end VLean.K.History
