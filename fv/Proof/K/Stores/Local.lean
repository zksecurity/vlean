import Proof.K.Range.Comparison
import Proof.K.Bounds.Match

set_option autoImplicit false
namespace VLean.K.Stores
open Swirl

/-- With no boundary contribution on this bus, a unit send needs a local
contribution outside the set of request counts. -/
theorem match_local {events boundary : List Event} {bus : Nat} {message : List F}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) (internal : bus ≠ 2)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ m : F, ((bus, message), m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  by_contra absent
  obtain ⟨m, hm, _⟩ := Balanced.match_send_suffix balanced small sent (by
    intro e he eq
    by_cases zero : e.2 = 0
    · exact .inl zero
    · right
      by_contra one
      have eventEq : e = ((bus, message), e.2) := Prod.ext eq rfl
      exact absent ⟨e.2, eventEq ▸ he, zero, one⟩)
  exact internal (boundaryBus _ hm)

/-- The origin of an emitted event in a successful evaluation, including
the AIR and trace at the same position in the verifier key order. -/
theorem event_origin {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {event : Event} (evaluation : evaluate c params pvs heights traces = some events)
    (mem : event ∈ events) :
    ∃ (index : Nat) (a : Air) (trace : Trace) (pv : Array F) (j : Nat)
      (out : List Event) (it : Interaction),
      c.airs[index]? = some a ∧ traces[index]? = some (some trace) ∧
      pvs[a.id]? = some pv ∧ j < trace.size ∧
      row a params (frameAt trace pv j) = some out ∧
      it ∈ a.interactions ∧ emit params (frameAt trace pv j) it = event := by
  obtain ⟨outputs, tables, flat⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  obtain ⟨tableOut, hout, hEvent⟩ := List.mem_flatten.mp (flat ▸ mem)
  obtain ⟨⟨a, t⟩, hentry, call⟩ := mapM_mem_out _ _ _ tables _ hout
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem hentry
  obtain ⟨airAt, traceAt⟩ := List.getElem?_zip_eq_some.mp atIndex
  obtain ⟨shape, pv, height, _, pvAt, _, facts⟩ := tableCall_facts _ _ _ _ _ _ _ call
  obtain ⟨j, hj, out, emitted, accepted⟩ := table_event_mem _ _ _ _ _ _ _ facts _ hEvent
  cases t with
  | none => simp at hj
  | some trace =>
    rw [(row_total accepted).2] at emitted
    obtain ⟨it, hit, eq⟩ := List.mem_map.mp emitted
    exact ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, hit, eq⟩

end VLean.K.Stores
