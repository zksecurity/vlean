import Proof.K.Slot.Quotient
import Proof.K.OpenExpr.Reading

/-! A rank-zero declaration request uses the type of the earlier
entry. The local identifier and earlier witness need not agree. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 Expressions ExportCore

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {id arity ty : F} {route : Route}
  {log : Log} {arena : Nat → Vector F 8} {valid : Entry → Prop}

private theorem import_layout (listed : route ∈ importRoutes) :
    (route.occurrence = 1 ∧ route.gateCol = 0 ∧
      (route.entry params r).info = (Limbs.row 50).read params r ∧
      ∃ p, Interface.plan route.air = some p) ∨
    (route.air = 211 ∧ route.occurrence = 10 ∧ (route.entry params r).info =
      (Limbs.row 59).read params r ∧ ∃ i < 4, route.gateCol = 6 + i) := by
  simp only [importRoutes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at listed
  rcases listed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  all_goals first
    | exact .inl ⟨rfl, rfl, rfl, _, rfl⟩
    | exact .inr ⟨rfl, rfl, rfl, i, hi, rfl⟩

theorem BoundImport.opening (row : BoundImport key params events id arity ty route a r out)
    (checked : Interface.checkInventory key = true)
    (quotients : Interface.checkQuotients key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (chain : Interface.RecChain log events) :
    TypeOpening log (route.entry params r).info arity ((importTypeDigest route).read params r) := by
  have on := row.live
  rw [← row.size, importTypeDigest]
  rcases import_layout (params := params) (r := r) row.listed with
    ⟨occ, gate, eq, p, somePlan⟩ | ⟨air, occ, eq, i, hi, gate⟩
  · have inv := List.all_eq_true.mp checked _ row.member
    rw [row.airId, somePlan] at inv
    rw [gate] at on
    rw [occ, eq, read_row, read_row]
    exact Interface.Plan.opening (p := p) inv compress row.accepted row.included on chain
  · rw [gate] at on
    rw [occ, eq]
    exact Interface.quotient_opening quotients replay row.member (row.airId.trans air)
      row.accepted hi on

/-- All four facts refer to the entry imported by the row answering
ConstType, including when another row imports the same declaration
without requesting a type. -/
theorem type_of_import {d : Decoders} {refs : References}
    (batch : Batch key params pvs heights traces events) (checked : checkImportTypes key = true)
    (layout : Interface.checkInventory key = true) (quotients : Interface.checkQuotients key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (chain : Interface.RecChain log events) (external : OpenExpr.ExternalReads d refs log traces events)
    (provider : Ranks.MatchedProvider key params events 24 [id,arity,ty,0]) :
    ∃ e digest, valid e ∧ Address.read traces id = e.address ∧
      TypeOpening log e.info arity digest ∧ readDigest log refs digest = readExpr d traces ty := by
  obtain ⟨route, a, r, out, row⟩ := bound_of_provider batch checked provider
  exact ⟨_, _, row.valid_entry replay compress good prior, row.address batch replay,
    row.opening layout quotients replay compress chain, (external.closed row.hash).eq⟩

end VLean.K.Slot
