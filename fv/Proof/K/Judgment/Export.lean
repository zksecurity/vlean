import Proof.K.Judgment.Boundary

/-! Each exported expression fact is backed by a judgment in the exporting
batch. The two open-expression requests bind its local identifiers to the
operands of the address seen by the next batch. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl J0 ExportCore

def Requested (events : List Event) (kind : Nat) (x y rank : F) : Prop :=
  ((17 + kind, [x, y] ++ (if kind = 4 then [1] else []) ++ [rank]), (1 : F)) ∈ events

def Exported (log : Log) (events : List Event) (e : Entry) : Prop :=
  ∃ (kind : Nat) (left right : Digest) (x y lx ly rank : F),
    Opens log kind left right e.address ∧
    ((118, x :: lx :: left), (1 : F)) ∈ events ∧
    ((118, y :: ly :: right), (1 : F)) ∈ events ∧ Requested events kind x y rank

theorem Layout.exported {b : Layout} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {log : Log}
    (listed : b ∈ layouts) (isExport : b.left = 7) (checked : checkBoundary key = true)
    (air : key.circuit.airs[b.air]? = some a)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (setup : Setup params log) (compress : UnitCompressLogged log events) :
    Exported log events (b.entry params r) := by
  obtain ⟨ops, addr, _, _⟩ := b.opening listed checked air accepted included live setup compress
  have inv := List.all_eq_true.mp checked b listed
  simp only [air, Bool.and_eq_true] at inv
  have request := included _ (L.row_emit accepted (of_decide_eq_true
    (List.all_eq_true.mp inv.2 b.request (by simp [interactions, isExport]))))
  unfold Operands at ops
  rw [isExport] at ops addr
  refine ⟨_, _, _, _, _, _, _, cell r.cur 2, addr, ops.1, ops.2, ?_⟩
  by_cases strict : b.kind = 4 <;>
    simpa [Requested, emit, Layout.request, total, live, strict] using request

/-- Only the four expression fact routes. Level comparisons use AIR 45
and have different payloads. -/
theorem export_of_provider {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {log : Log} {route : Route}
    {bus : Nat} {occurrence : F} {core : Digest}
    (keys : KeyChecks key) (checked : checkBoundary key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (selected : route.air ∈ [37,39,41,43]) (setup : Setup params log)
    (compress : UnitCompressLogged log events) :
    Exported log events (route.entry params r) := by
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp keys.decoded).1).2
  obtain ⟨j, pos⟩ := List.getElem?_of_mem member
  have id := (HeightLimit.covers_at cover pos).1.symm.trans provider.airId
  rw [id] at pos
  have routes' : route ∈ routes.filter (fun t => decide (t.air ∈ [37,39,41,43])) :=
    List.mem_filter.mpr ⟨provider.listed, decide_eq_true selected⟩
  let template := fun i : Nat =>
    (⟨i, 20, 120, 1, 95, 0, .chain 15 (.row 63) (.params 304) (.params 352) 71⟩ : Route)
  change route ∈ [37,39,41,43].map template at routes'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp routes'
  have existsLayout : ∃ k, (⟨i,k,7,47⟩ : Layout) ∈ layouts := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
  obtain ⟨k, listed⟩ := existsLayout
  have result := Layout.exported listed rfl checked pos provider.accepted provider.included
    provider.live setup compress
  simpa only [Route.entry, template, read_row, read_params, Layout.entry] using result

end VLean.K.Judgment
