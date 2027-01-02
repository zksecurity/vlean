import Proof.K.Point.Addresses
import Proof.K.Slot.Kind.Import
import Proof.K.History.Producers
import Proof.K.BlockExport
import Proof.K.Point.Quotient.Setup
import Proof.EndToEnd.Readback.Pins.Address

/-! A point address fixes the kind on both sides of a transfer.
An interface for an exported judgment cannot serve an import of a
declaration. Quotient and grouped member addresses have separate tags. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore
open private path8722 path8725 path8729 path8733 from Proof.EndToEnd.Readback.Pins.Address

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {e : Entry} {log : Log} {arena : Nat → Vector F 8}

set_option maxRecDepth 20000 in
theorem quotient_tag (replay : SetupReplay arena params log) (good : ¬Bad log)
    (i : Fin 4) : tag log (paramDigest params (1392 + 32 * i.val)) = 56 := by
  fin_cases i
  · change tag log (paramDigest params (16 * 87)) = 56
    rw [tag, root_digest replay (i := 87) (node := 8722) (by rfl), path8722 replay good]; rfl
  · change tag log (paramDigest params (16 * 89)) = 56
    rw [tag, root_digest replay (i := 89) (node := 8725) (by rfl), path8725 replay good]; rfl
  · change tag log (paramDigest params (16 * 91)) = 56
    rw [tag, root_digest replay (i := 91) (node := 8729) (by rfl), path8729 replay good]; rfl
  · change tag log (paramDigest params (16 * 93)) = 56
    rw [tag, root_digest replay (i := 93) (node := 8733) (by rfl), path8733 replay good]; rfl

private theorem cases_of_listed (listed : route ∈ routes) :
    route.air ∈ [37,39,41,43,45] ∨ route.air ∈ [201,202,203,204] ∨ route.air = 211 ∨
      route.air ∈ [212,213,214,242] := by
  have inv : routes.all (fun r => decide (r.air ∈ [37,39,41,43,45] ∨
    r.air ∈ [201,202,203,204] ∨ r.air = 211 ∨ r.air ∈ [212,213,214,242])) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed)

theorem point_or_fact (replay : SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events)
    (grouped : checkBlockAddresses key = true)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (point : tag log (route.entry params r).address ∈ ([48,49,50,51] : List F)) :
    route.air ∈ [201,202,203,204] ∨ route.air ∈ [37,39,41,43,45] := by
  rcases cases_of_listed active.listed with fact | single | quot | block
  · exact .inr fact
  · exact .inl single
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    rw [Point.Quotient.entry_address, ← Point.Quotient.member_address replay] at point
    unfold Point.Quotient.memberPin Point.Quotient.formerPin at point
    rw [quotient_tag replay good] at point
    exact absurd point (by decide)
  · obtain ⟨header, payload, first, path⟩ :=
      active.block_address_opening grouped member block replay compress
    have head : header.headD 0 = 54 := by cases header <;> simp_all only [List.head?_nil,
      List.head?_cons, Option.some.injEq, List.headD_cons, reduceCtorEq]
    rw [tag, blocks_of_absorb good path, List.headD_cons, head] at point
    exact absurd point (by decide)

theorem point_address_tag (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (addresses : Point.checkAddresses key = true)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (single : route.air ∈ [201,202,203,204]) :
    tag log (route.entry params r).address = ofNat (route.air - 201) + 48 := by
  rw [tag, blocks_of_absorb good (Point.address_opening member active single addresses compress)]
  change ofNat (route.air - 201 + 48) = _
  simp at single
  rcases single with eq | eq | eq | eq <;> rw [eq] <;> decide

theorem fact_interface (replay : SetupReplay arena params log) (good : ¬Bad log)
    {bus : Nat} {index : F} {core : Digest}
    (provider : ExportCore.ProviderRow route a params r out events bus index core)
    (fact : route.air ∈ [37,39,41,43,45]) :
    tag log (route.entry params r).info = 73 := by
  have info : (route.entry params r).info = paramDigest params 304 := by
    have listed : route ∈ routes.filter (fun t => decide (t.air ∈ [37,39,41,43,45])) :=
      List.mem_filter.mpr ⟨provider.listed, decide_eq_true fact⟩
    change route ∈ [_,_,_,_,_] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl <;> exact read_params params r 304
  rw [info, tag, blocks_of_absorb good (Judgment.Setup.of_replay replay).info]
  rfl

theorem point_interface (replay : SetupReplay arena params log) (good : ¬Bad log)
    (grouped : checkBlockAddresses key = true) (addresses : Point.checkAddresses key = true)
    (points : Point.checkInventory key = true)
    (source : Produced key params log e)
    (point : tag log e.address ∈ ([48,49,50,51] : List F)) :
    tag log e.info = tag log e.address + 16 ∨ tag log e.info = 73 := by
  obtain ⟨_, _, route, _, r, _, _, _, _, _, compress, member, provider, rfl⟩ := source
  rcases point_or_fact replay good compress grouped member provider.active point with single | fact
  · left
    obtain ⟨value, _, _, eq, opened⟩ :=
      Point.info_opening points member provider single compress
    rw [point_address_tag compress good addresses member provider.active single, tag,
      blocks_of_absorb good opened]
    change value = _
    rw [eq]
    simp at single
    rcases single with h | h | h | h <;> rw [h] <;> decide
  · right
    exact fact_interface replay good provider fact

end VLean.K.Slot.Kind
