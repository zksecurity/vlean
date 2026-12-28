import Proof.K.History.Batch
import Proof.K.Slot.Kind.Grouped

set_option autoImplicit false
namespace VLean.K.Slot.PointNames

open Swirl J0 Expressions ExportCore
open private point_routes from Proof.K.Point.Opening
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id kind last : F} {fields tail : List F}
  {log : Log}

theorem slot_agrees (batch : Batch key params pvs heights traces events)
    (read : ((7, id :: fields), (1 : F)) ∈ events)
    (other : ((7, id :: tail), (1 : F)) ∈ events) : fields = tail := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  exact Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) read other

private theorem slot_name (batch : Batch key params pvs heights traces events)
    (read : ((7, id :: fields), (1 : F)) ∈ events)
    {start : Nat} (index : cell r.cur start = id)
    (other : ((7, L.cols r.cur start 24), (1 : F)) ∈ events) :
    (fields.drop 7).take 8 = Point.digest r (start + 8) := by
  have sent : ((7, id :: L.cols r.cur (start + 1) 23), (1 : F)) ∈ events := by
    rw [← index]
    exact other
  rw [slot_agrees batch read sent]
  rfl

/-- At a point admission the slot and the second address block use the same columns. -/
theorem local_name (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (declarations : Judgment.Constants.checkDeclarationRanks key = true)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (source : SourceRow key params events 26 id [last] route a r out)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (point : kind ∈ ([0, 1, 2, 3] : List F)) :
    ((kind :: tail).drop 7).take 8 = (blocks log (route.entry params r).address).getD 1 [] := by
  have routing := Judgment.Routing.of_batch batch layout.points.judgments layout.points.ranks
  have active := source.active
  rcases cases_of_listed active.listed with fact | single | quot | grouped
  · exact (not_fact source.listed fact).elim
  · rw [blocks_of_absorb good (Point.address_opening source.member active single
      layout.addresses compress)]
    rcases point_routes active.listed single with rfl | rfl | rfl | rfl
    · exact slot_name batch read source.slot
        (Point.Axiom.premises_of_provider layout.points.axiomRow routing source.member active rfl).slot
    · exact slot_name batch read source.slot
        (Point.Definition.premises_of_provider layout.points.definitionRow routing source.member
          active (.inl rfl)).slot
    · exact slot_name batch read source.slot
        (active.theorem_admission_requests layout.points.theoremRow source.member rfl).slot
    · exact slot_name batch read source.slot
        (Point.Definition.premises_of_provider layout.points.definitionRow routing source.member
          active (.inr rfl)).slot
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    have prem := Point.Quotient.premises_of_provider layout.quotientRows declarations batch
      routing source.member active
    have actual := prem.own
    have index : cell r.cur 19 = id := source.slot
    rw [index] at actual
    have eq := (List.cons.inj (slot_agrees batch read actual)).1
    rw [eq, prem.ownKind] at point
    fin_cases i <;> exact absurd point (by decide)
  · rw [← source.slot] at read
    rw [Kind.grouped_slot_kind batch layout.groupedSlots source.member active grouped read] at point
    have disjoint : routes.all (fun t => decide (t.air ∈ [212,213,214,242] →
        (4 + Kind.groupedRole t) ∉ ([0,1,2,3] : List F))) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp disjoint route active.listed) grouped point).elim

end VLean.K.Slot.PointNames
