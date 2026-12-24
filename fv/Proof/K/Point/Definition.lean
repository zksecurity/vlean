import Proof.K.Point.Definition.Rows
import Proof.K.Expressions.Closure
import Proof.K.Judgment.Batch

/-! AIRs 202 and 204 admit a point with a checked body. The Core point
constructor publishes that body only in the transparent case. -/

set_option autoImplicit false
namespace VLean.K.Point

open Swirl Core Core.Families Core.Admission Expressions

/-- Both admission AIRs lay out the slot, arity, type and body in the
same columns. The AIR id selects the declaration's publication policy. -/
def Reading.definitionPoint (d : Reading) (id : Nat) (r : Frame) (name : ConLeche.Name) :
    Core.Admission.Point :=
  let body := d.expr (cell r.cur 34)
  ⟨d.slot (cell r.cur 30), name, (cell r.cur 32).val, d.expr (cell r.cur 33),
    if id = 202 then .definition body else .opaqueDecl body⟩

private theorem definitionPoint_body (d : Reading) (id : Nat) (r : Frame) (name : ConLeche.Name) :
    (d.definitionPoint id r name).value.body? = some (d.expr (cell r.cur 34)) := by
  by_cases transparent : id = 202 <;> simp [Reading.definitionPoint, transparent, PointValue.body?]

end VLean.K.Point

namespace VLean.K.ExportCore

open Swirl Core Core.Families Core.Admission Expressions Point

/-- A definition or opaque export provider admits the declaration decoded
from its own slot. The induction hypothesis covers only judgments whose
matched ranks are strictly below this row's admission rank. -/
theorem ProviderRow.definition_pointStep {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {route : Route} {a : Air} {r : Frame} {out events : List Event} {bus : Nat} {index : F}
    {core : J0.Digest} {Γ : Context} {slot : J0.Digest → Nat}
    {name : ConLeche.Name} {reserved : Core.Admission.Point → Prop}
    (inventory : Point.Definition.checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (levels : Levels.checkAir key = true)
    (arrays : Arrays.checkInventory key = true)
    (slots : Slot.checkInventory key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (admission : Point.Definition.IsAdmission route.air)
    (ih : Point.Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Ranks.parentRank r).val)
    (fresh : Fresh Γ (slot (route.entry params r).address))
    (authentic : reserved
      (((Judgment.decoder key params events slot traces).reading traces).definitionPoint route.air r name)) :
    let point := ((Judgment.decoder key params events slot traces).reading traces).definitionPoint route.air r name
    PointStep reserved Γ point (publishPoint Γ point) := by
  let d := Judgment.decoder key params events slot traces
  let read := d.reading traces
  let point := read.definitionPoint route.air r name
  change PointStep reserved Γ point (publishPoint Γ point)
  have premises := Point.Definition.premises_of_provider inventory
    (Judgment.Routing.of_batch batch judgments ranks) member provider admission
  have address := Address.read_slot (fields := L.cols r.cur 31 23) batch premises.slot
  have sameAddress : Address.read traces (cell r.cur 30) = (route.entry params r).address :=
    address.trans (premises.address.symm.trans (Point.Definition.provider_address provider admission).symm)
  have freshPoint : Fresh Γ point.index := by
    change Fresh Γ (slot (Address.read traces (cell r.cur 30)))
    rwa [sameAddress]
  have agrees : d.Agrees traces events := Arrays.agrees batch levels arrays d
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨typeClosed, bodyClosed⟩ := Slot.theorem_slot_closed
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 slots batch.evaluation balance boundary
    batch.bounds (batch.slotReading expressions agrees) premises.slot premises.hasValue
  obtain ⟨_, trace, j, found⟩ := batch.lookupExpr (id := cell r.cur 61)
    (fields := L.cols r.cur 62 8) premises.sort
  have kind := Option.some.inj (fields_cell (offset := 0) found (by change 0 < 8; decide))
  have level := Option.some.inj (fields_cell (offset := 1) found (by change 1 < 8; decide))
  change cell r.cur 63 = cell (frameAt trace #[] j).cur 10 at level
  have readSort := batch.read_sort d found (kind.symm.trans premises.sortKind)
  rw [← level, premises.sortLevel] at readSort
  refine .admit freshPoint authentic (typeClosed _ rfl) (read.level (cell r.cur 54))
    ⟨_, ih.check premises.typeCheck.1 premises.typeCheck.2, ?_⟩ ?_ ?_
  · change Reduces Γ (readExpr d traces (cell r.cur 1)) (.sort (d.readLevel (cell r.cur 54)))
    rw [← readSort]
    rcases premises.typeReduction with ⟨_, same⟩ | ⟨_, lt, reduced⟩
    · exact .inl (congrArg read.expr same)
    · exact .inr (ih.red lt reduced)
  · intro body eq
    change (read.definitionPoint route.air r name).value.body? = some body at eq
    rw [Point.definitionPoint_body] at eq
    cases Option.some.inj eq
    refine ⟨bodyClosed _ rfl, _, ih.check premises.bodyCheck.1 premises.bodyCheck.2, ?_⟩
    rcases premises.bodyConversion with ⟨_, same⟩ | ⟨_, lt, converted⟩
    · exact .inl (congrArg read.expr same)
    · exact .inr (ih.defeq (mode := false) lt converted)
  · intro proof eq
    by_cases transparent : route.air = 202 <;> simp [point, Reading.definitionPoint, transparent] at eq

end VLean.K.ExportCore
