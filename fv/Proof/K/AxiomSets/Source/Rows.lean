import Proof.K.AxiomSets.Union
import Proof.K.Slot.SourceRow
import Proof.K.Point.Opening

/-! The AXSET commitment of a declaration row. Every row that answers a
declaration request, local or imported, reads its own Slot record and opens
the set in that record's AXSET field. The digest it reads is the axiom set of
the entry that the same row hashes into its CORE. No export multiplicity is
involved, only the selector of the row. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Source
open Swirl Expressions ExportCore Slot

/-- The limbs that the CORE of a route takes for its axiom set. A quotient
uses the empty set of the setup. -/
def limbs (route : Route) : Limbs :=
  match route.computation with
  | .chain _ _ _ axiomSet _ => axiomSet
  | .quotient _ => .params 352

theorem limbs_read (route : Route) (params : Array F) (r : Frame) :
    (limbs route).read params r = (route.entry params r).axiomSet := by
  unfold limbs Route.entry
  cases route.computation with
  | chain => rfl
  | quotient => exact read_params params r 352

/-- The routes that answer a declaration request: the local ones on bus 26
and the imports on bus 27. -/
def declarations : List Route := sources 26 ++ sources 27

/-- `set` reads the AXSET field of `slot` under the selector of the route, and
its digest is the axiom set of the entry, as the same columns or by equations
under that selector. -/
def readsSet (a : Air) (route : Route) (slot set : Interaction) : Bool :=
  match slot.message, set.message with
  | _ :: _ :: _ :: _ :: _ :: _ :: ax :: _ :: _, id :: _ :: _ :: digest =>
    set.bus == 34 && id == ax && set.count == .cur route.gateCol &&
      (digest == (limbs route).exprs || Address.tied a set.count digest (limbs route).exprs)
  | _, _ => false

/-- One Slot request carries the address of the entry and the set that is read. -/
def checkRoute (a : Air) (route : Route) : Bool :=
  a.interactions.any fun slot =>
    tiesSlot a route slot && a.interactions.any (readsSet a route slot)

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => declarations.all fun route =>
    a.id != route.air || checkRoute a route

variable {key : OracleCircuit} {params : Array F} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {bus : Nat}

theorem declaration_of_source (listed : route ∈ sources bus) : route ∈ declarations := by
  by_cases h : bus = 27
  · exact List.mem_append_right _ (h ▸ listed)
  · refine List.mem_append_left _ ?_
    simpa only [sources, h, ite_false, show (26 : Nat) ≠ 27 by decide] using listed

/-- The AIRs with the local declaration routes. -/
def localAirs : List Nat := [201, 202, 203, 204, 211, 212, 213, 214, 242]

theorem local_listed (listed : route ∈ routes) (air : route.air ∈ localAirs) :
    route ∈ sources 26 := by
  have inv : routes.all (fun t => decide (t.air ∈ localAirs → (t.bus == 45) = true)) = true := by
    decide
  have bus := of_decide_eq_true (List.all_eq_true.mp inv route listed) air
  exact List.mem_filter.mpr ⟨listed, bus⟩

theorem local_air (listed : route ∈ sources 26) : route.air ∈ localAirs := by
  have inv : (sources 26).all (fun t => decide (t.air ∈ localAirs)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed)

/-- What an enabled declaration row sends: its Slot record, whose address is
tied to the entry, and a read of the set in that record. The digest of the
read is the axiom set of the entry. -/
structure Requests (events : List Event) (params : Array F) (route : Route) (a : Air)
    (r : Frame) (kind universes ty value hasValue ax rank : F) (tail : List F) : Prop where
  slot : ((7, cell r.cur route.occurrence :: kind :: universes :: ty :: value :: hasValue ::
    ax :: rank :: tail), (1 : F)) ∈ events
  tied : ∃ it ∈ a.interactions, tiesSlot a route it = true
  reads : ∃ len flag, Reads events ax len flag (route.entry params r).axiomSet

theorem requests_of_row (inv : checkInventory key = true) (member : a ∈ key.circuit.airs)
    (listed : route ∈ declarations) (airId : a.id = route.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) :
    ∃ kind universes ty value hasValue ax rank tail,
      Requests events params route a r kind universes ty value hasValue ax rank tail := by
  have chk := List.all_eq_true.mp (List.all_eq_true.mp inv a member) route listed
  simp only [airId, bne_self_eq_false, Bool.false_or] at chk
  obtain ⟨slot, slotMem, chk⟩ := List.any_eq_true.mp chk
  obtain ⟨ties, chk⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨set, setMem, chk⟩ := List.any_eq_true.mp chk
  have tied : ∃ it ∈ a.interactions, tiesSlot a route it = true := ⟨slot, slotMem, ties⟩
  unfold readsSet at chk
  split at chk
  · rename_i ix kind universes ty value hasValue ax rank tail id len flag digest slotMsg setMsg
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at chk
    obtain ⟨⟨⟨setBus, rfl⟩, setCount⟩, same⟩ := chk
    simp only [tiesSlot, slotMsg, Bool.and_eq_true, beq_iff_eq] at ties
    obtain ⟨⟨⟨slotBus, rfl⟩, slotCount⟩, _⟩ := ties
    have slotSent := included _ (L.row_emit accepted slotMem)
    have setSent := included _ (L.row_emit accepted setMem)
    have on : total params r (.cur route.gateCol) = 1 := live
    simp only [emit, slotMsg, slotBus, slotCount, on, List.map_cons] at slotSent
    simp only [emit, setMsg, setBus, setCount, on, List.map_cons] at setSent
    have eq : digest.map (total params r) = (route.entry params r).axiomSet := by
      rw [← limbs_read]
      rcases same with same | same
      · rw [same]; rfl
      · exact Address.tied_sound (row_total accepted).1 (by rw [setCount]; exact on) same
    rw [eq] at setSent
    exact ⟨_, _, _, _, _, _, _, _, slotSent, tied, _, _, setSent⟩
  · contradiction

end VLean.K.AxiomSets.Source
