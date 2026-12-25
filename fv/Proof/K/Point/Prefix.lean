import Proof.K.Point.Local

/-! Local declaration reads in the strictly earlier prefix. A point seen
twice may have different hidden proof terms. The equality required here
is only on the data that the two lookup buses can read. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Core Core.Families Core.Admission Expressions ExportCore Judgment

/-- The prefix covers every active point below the current rank. In
particular, a slot can be inspected without a separate ConstType request. -/
def InPrefix (key : OracleCircuit) (params : Array F) (events : List Event)
    (d : Reading) (prior : List Declaration) (limit : Nat) : Prop :=
  ∀ {route : Route} {a : Air} {r : Frame} {out : List Event}, a ∈ key.circuit.airs →
    ActiveRow route a params r out events → route.air ∈ [201,202,203,204] →
    (rank route.air r).val < limit →
    ∃ p, Declaration.point p ∈ prior ∧
      let row := d.point route.air r p.name
      p.index = row.index ∧ p.universes = row.universes ∧ p.type = row.type ∧
        p.value.published? = row.value.published?

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {d : Decoders} {Γ : Context} {limit : Nat} {prior : List Declaration} {log : J0.Log}

theorem InPrefix.published {reading : Reading} (earlier : InPrefix key params events reading prior limit)
    (history : Admits prior Γ) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air ∈ [201,202,203,204])
    (lt : (rank route.air r).val < limit) :
    ∃ name, Published Γ (reading.point route.air r name) := by
  obtain ⟨p, mem, index, arity, ty, value⟩ := earlier member h air lt
  exact ⟨p.name, (published_of_mem history mem).of_same_fields index arity ty value⟩

open private point_routes from Proof.K.Point.Opening

private theorem published_type {name : ConLeche.Name}
    (listed : route ∈ routes) (air : route.air ∈ [201,202,203,204])
    (h : Published Γ ((d.reading traces).point route.air r name)) (q : Nat) :
    Γ.1.constType (d.slot (cell r.cur route.occurrence)) (cell r.cur (arityCol route.air)).val
      (readExpr d traces (cell r.cur (typeCol route.air))) q := by
  rcases point_routes listed air with rfl | rfl | rfl | rfl <;> exact h.type q

theorem InPrefix.localTypes_of_extension {Δ : Context} (earlier : InPrefix key params events (d.reading traces) prior limit)
    (history : Admits prior Γ) (checks : Checks key) (stages : Slot.Staged.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (extend : ∀ i u t q, Γ.1.constType i u t q → Δ.1.constType i u t q)
    (blocks : LocalTypes key params pvs traces events d Δ log limit
      (fun i => i ∈ [211,212,213,214,242])) :
    LocalTypes key params pvs traces events d Δ log limit := by
  intro id arity ty q kind value hasValue ax last tail route a r out _ req sent nz lt le bound
    position source address opened
  by_cases point : route.air ∈ [201,202,203,204]
  · obtain ⟨final, ar, term⟩ := point_type_rank checks batch stages sent position source point
    obtain ⟨_, fact⟩ := earlier.published history source.member source.active point
      (final.symm ▸ lt)
    apply extend
    rw [← source.slot, ar, term]
    exact published_type source.active.listed point fact _
  have covered : (Slot.sources 26).all (fun s =>
      decide (s.air ∈ [201,202,203,204] ∨ s.air ∈ [211,212,213,214,242])) = true := by decide
  have other := (of_decide_eq_true (List.all_eq_true.mp covered route source.listed)).resolve_left point
  exact blocks other req sent nz lt le bound position source address opened

theorem InPrefix.localTypes {Δ : Context} (earlier : InPrefix key params events (d.reading traces) prior limit)
    (history : Admits prior Γ) (checks : Checks key) (stages : Slot.Staged.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (same : Δ.1.constType = Γ.1.constType)
    (blocks : LocalTypes key params pvs traces events d Δ log limit
      (fun i => i ∈ [211,212,213,214,242])) :
    LocalTypes key params pvs traces events d Δ log limit :=
  earlier.localTypes_of_extension history checks stages batch
    (by rw [same]; exact fun _ _ _ _ h => h) blocks

private def definitionRoute : Route :=
  ⟨202, 44, 45, 30, 237, 0, .chain 41 (.row 153) (.row 177) (.row 204) 213⟩

theorem InPrefix.localValues {Δ : Context} (earlier : InPrefix key params events (d.reading traces) prior limit)
    (history : Admits prior Γ) (same : Δ.1.constValue = Γ.1.constValue) :
    Delta.LocalValues key params pvs traces events d Δ limit := by
  constructor
  intro id value q trace j fields a r out req _ provider lt
  have row := provider.source
  have active : ActiveRow definitionRoute a params r out events :=
    ⟨(by simp [routes, definitionRoute]), row.airId, row.accepted, row.included, row.live⟩
  obtain ⟨_, _, _, eq⟩ := row.matched
  have fieldsEq : [cell r.cur 30, cell r.cur 34, cell r.cur 91] = [id,value,q] :=
    congrArg (fun e : Event => e.1.2) eq
  simp only [List.cons.injEq, and_true] at fieldsEq
  obtain ⟨rfl, rfl, rfl⟩ := fieldsEq
  obtain ⟨_, fact⟩ := earlier.published history row.member active (by decide) lt
  rw [same]
  exact fact.value _ rfl _

end VLean.K.Point
