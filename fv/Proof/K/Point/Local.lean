import Proof.K.Point.Published
import Proof.K.Slot.Staged

/-! A point type can be requested through an ordinary declaration
source on bus 26. A definition body has a separate bus 25 provider.
Both paths use the point's actual final rank. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Core.Families Expressions ExportCore
open private point_routes from Proof.K.Point.Opening

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {id kind arity ty value hasValue ax last q : F} {tail : List F}
  {d : Decoders} {Γ : Context} {limit : Nat}

/-- Slot columns shared by the type lookup and the declaration row. -/
structure SlotFields (events : List Event) (route : Route) (r : Frame) : Prop where
  record : ∃ k v hv axs rest,
    ((7, cell r.cur route.occurrence :: k :: cell r.cur (arityCol route.air) ::
      cell r.cur (typeCol route.air) :: v :: hv :: axs :: rank route.air r :: rest), (1 : F)) ∈ events ∧
    k = ofNat (route.air - 201) ∧ v = cell r.cur (if route.air = 201 then 25 else 34)

theorem slot_fields (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (air : route.air ∈ [201,202,203,204]) : SlotFields events route r := by
  have routing := Judgment.Routing.of_batch batch checks.judgments checks.ranks
  constructor
  rcases point_routes h.listed air with rfl | rfl | rfl | rfl
  · have row := Axiom.premises_of_provider checks.axiomRow routing member h rfl
    refine ⟨cell r.cur 22, cell r.cur 25, cell r.cur 26, cell r.cur 27, L.cols r.cur 29 16, ?_,
      row.slotKind, rfl⟩
    change ((7, cell r.cur 21 :: cell r.cur 22 :: cell r.cur 23 :: cell r.cur 24 ::
      cell r.cur 25 :: cell r.cur 26 :: cell r.cur 27 :: Axiom.parentRank r :: _), (1 : F)) ∈ events
    rw [← row.slotRank]
    exact row.slot
  · have row := Definition.premises_of_provider checks.definitionRow routing member h (.inl rfl)
    refine ⟨cell r.cur 31, cell r.cur 34, cell r.cur 35, cell r.cur 36, L.cols r.cur 38 16, ?_,
      row.slotKind, rfl⟩
    change ((7, cell r.cur 30 :: cell r.cur 31 :: cell r.cur 32 :: cell r.cur 33 ::
      cell r.cur 34 :: cell r.cur 35 :: cell r.cur 36 :: Ranks.parentRank r :: _), (1 : F)) ∈ events
    rw [← row.slotRank]
    exact row.slot
  · have row := h.theorem_admission_requests checks.theoremRow member rfl
    refine ⟨cell r.cur 31, cell r.cur 34, cell r.cur 35, cell r.cur 36, L.cols r.cur 38 16, ?_,
      row.slotKind, rfl⟩
    change ((7, cell r.cur 30 :: cell r.cur 31 :: cell r.cur 32 :: cell r.cur 33 ::
      cell r.cur 34 :: cell r.cur 35 :: cell r.cur 36 :: cell r.cur 91 :: _), (1 : F)) ∈ events
    rw [← row.slotRank]
    exact row.slot
  · have row := Definition.premises_of_provider checks.definitionRow routing member h (.inr rfl)
    refine ⟨cell r.cur 31, cell r.cur 34, cell r.cur 35, cell r.cur 36, L.cols r.cur 38 16, ?_,
      row.slotKind, rfl⟩
    change ((7, cell r.cur 30 :: cell r.cur 31 :: cell r.cur 32 :: cell r.cur 33 ::
      cell r.cur 34 :: cell r.cur 35 :: cell r.cur 36 :: Ranks.parentRank r :: _), (1 : F)) ∈ events
    rw [← row.slotRank]
    exact row.slot

theorem point_type_rank (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (stages : Slot.Staged.checkInventory key = true)
    (sent : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events)
    (position : Slot.Available events id kind ty last q)
    (source : Slot.SourceRow key params events 26 id [last] route a r out)
    (air : route.air ∈ [201,202,203,204]) :
    rank route.air r = q ∧ arity = cell r.cur (arityCol route.air) ∧ ty = cell r.cur (typeCol route.air) := by
  obtain ⟨_, _, _, _, _, lookup, tag, _⟩ :=
    (slot_fields checks batch source.member source.active air).record
  rw [source.slot] at lookup
  obtain ⟨_, balance, ext⟩ := batch.balance
  have eq := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent lookup
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, ar, term, _, _, _, final, _⟩ := eq
  have point : kind ∈ [0,1,2,3] := by
    rw [tag]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at air
    rcases air with e | e | e | e <;> rw [e] <;> decide
  exact ⟨final.symm.trans (position.rank_eq_of_point_kind batch stages sent point), ar, term⟩

end VLean.K.Point
