import Proof.K.Point.Axiom
import Proof.K.Point.Definition
import Proof.K.Point.Export

/-! The judgment and admission rules may use a declaration before anyone
exports it. The live gate is enough to recover the point step, whether
we found the row through an export, the slot store, or a definition lookup. -/

set_option autoImplicit false
namespace VLean.K
open Swirl Core Core.Families Core.Admission Expressions ExportCore

theorem Slot.SourceRow.active {key : OracleCircuit} {params : Array F} {events : List Event}
    {id last : F} {route : Route} {a : Air} {r : Frame} {out : List Event}
    (h : Slot.SourceRow key params events 26 id [last] route a r out) :
    ActiveRow route a params r out events :=
  ⟨(List.mem_filter.mp h.listed).1, h.airId, h.accepted, h.included, h.live⟩

namespace Point

structure Checks (key : OracleCircuit) : Prop where
  axiomRow : Axiom.checkInventory key = true
  definitionRow : Definition.checkInventory key = true
  theoremRow : checkInventory key = true
  parent : Ranks.checkAdmissionInventory key = true
  slots : Slot.checkInventory key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true

def rank (air : Nat) (r : Frame) : F :=
  if air = 201 then Axiom.parentRank r else Ranks.parentRank r

def Reading.point (d : Reading) (air : Nat) (r : Frame) (name : ConLeche.Name) :
    Core.Admission.Point :=
  if air = 201 then d.axiomPoint r name
  else if air = 203 then d.theoremDecl r name
  else d.definitionPoint air r name

end Point

namespace ExportCore.ActiveRow
open Point

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {Γ : Context} {slot : J0.Digest → Nat}
  {name : ConLeche.Name} {reserved : Core.Admission.Point → Prop}

theorem theorem_pointStep (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air = 203)
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Ranks.parentRank r).val)
    (fresh : Fresh Γ (slot (route.entry params r).address))
    (authentic : reserved
      (((Judgment.decoder key params events slot traces).reading traces).theoremDecl r name)) :
    let point := ((Judgment.decoder key params events slot traces).reading traces).theoremDecl r name
    PointStep reserved Γ point (publishPoint Γ point) := by
  let d := Judgment.decoder key params events slot traces
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have req := h.theorem_admission_requests inv.theoremRow member air
  have providers := req.judgment_providers batch.decoded inv.judgments
    batch.evaluation balance boundary
  have stores := req.store_rows batch.decoded batch.stores batch.evaluation balance boundary
  have descent := (h.theorem_admission_rank_descent inv.theoremRow inv.parent
    inv.ranks member air batch.bounds providers.matched).2
  have address := Address.read_slot (fields := L.cols r.cur 31 23) batch req.slot
  have same := address.trans (req.address.symm.trans (h.theorem_address air).symm)
  rw [← same] at fresh
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  have closed := req.closed batch inv.slots inv.expressions agrees
  have levels := Levels.read_interprets batch.decoded batch.stores inv.levels
    batch.evaluation balance boundary
  have read := batch.readsSort d (fun found => (levels _ _ _ _ found).isZero_of_flag)
  exact providers.pointStep descent stores read ih fresh authentic closed.1 closed.2

/-- All four point declarations use the same context and the exact rank
of this row, regardless of which register was queried. -/
theorem pointStep (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air ∈ [201,202,203,204])
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (rank route.air r).val)
    (fresh : Fresh Γ (slot (route.entry params r).address))
    (authentic : reserved
      (((Judgment.decoder key params events slot traces).reading traces).point route.air r name)) :
    let point := ((Judgment.decoder key params events slot traces).reading traces).point route.air r name
    PointStep reserved Γ point (publishPoint Γ point) := by
  by_cases ax : route.air = 201
  · simp only [Reading.point, rank, ite_eq_left ax] at ih authentic ⊢
    exact h.axiom_pointStep inv.axiomRow inv.judgments inv.ranks inv.expressions
      inv.levels inv.arrays inv.slots batch member ax ih fresh authentic
  simp only [Reading.point, rank, ite_eq_right ax] at ih authentic ⊢
  by_cases thm : route.air = 203
  · simp only [ite_eq_left thm] at authentic ⊢
    exact h.theorem_pointStep inv batch member thm ih fresh authentic
  simp only [ite_eq_right thm] at authentic ⊢
  have body : Definition.IsAdmission route.air := by
    simpa [Definition.IsAdmission, ax, thm] using air
  exact h.definition_pointStep inv.definitionRow inv.judgments inv.ranks inv.expressions
    inv.levels inv.arrays inv.slots batch member body ih fresh authentic

end ExportCore.ActiveRow
end VLean.K
