import Proof.K.Point.Axiom.Rows
import Proof.K.Expressions.Closure
import Proof.K.Judgment.Batch

/-! AIR 201 publishes an axiom declaration after checking its type in the
preceding context. The Core rule has no body or theorem-specific premise for
this point value. -/

set_option autoImplicit false
namespace VLean.K.Point

open Swirl Core.Admission

/-- Decode the axiom from its own slot. The caller supplies the name and
authenticates the resulting point against the reserved declaration policy. -/
def Reading.axiomPoint (d : Reading) (r : Frame) (name : ConLeche.Name) : Core.Admission.Point :=
  ⟨d.slot (cell r.cur 21), name, (cell r.cur 23).val, d.expr (cell r.cur 24), .axiomDecl⟩

end VLean.K.Point

namespace VLean.K.Point.Axiom

open Swirl Core.Families Expressions

/-- The matched slot-store row supplies a closed type under the slot's
universe count. Its type check is unconditional on the value flag. -/
theorem type_closed {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {r : Frame}
    (slots : Slot.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    {d : Decoders} (agrees : d.Agrees traces events)
    (premises : Premises key params pvs traces events r) :
    Closed (cell r.cur 23).val (readExpr d traces (cell r.cur 24)) := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have sent : ((7, cell r.cur 21 :: cell r.cur 22 :: cell r.cur 23 :: cell r.cur 24 ::
      cell r.cur 25 :: cell r.cur 26 :: L.cols r.cur 27 18), (1 : F)) ∈ events := premises.slot
  have closure := Slot.closure_of_lookup (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
    slots batch.evaluation balance boundary batch.bounds sent
  exact closure.1.closed (batch.slotReading expressions agrees) rfl

end VLean.K.Point.Axiom

namespace VLean.K.ExportCore

open Swirl Core Core.Families Core.Admission Expressions Point

/-- The AIR 201 export provider admits the declaration decoded from its
slot in an arbitrary preceding context. The judgment hypotheses apply
only to matched providers below the admission rank. -/
theorem ProviderRow.axiom_pointStep {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {route : Route} {a : Air} {r : Frame} {out events : List Event} {bus : Nat} {index : F}
    {core : J0.Digest} {Γ : Context} {slot : J0.Digest → Nat}
    {name : ConLeche.Name} {reserved : Core.Admission.Point → Prop}
    (inventory : Point.Axiom.checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (levels : Levels.checkAir key = true)
    (arrays : Arrays.checkInventory key = true)
    (slots : Slot.checkInventory key = true)
    (batch : Expressions.Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (admission : route.air = 201)
    (ih : Point.Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Point.Axiom.parentRank r).val)
    (fresh : Fresh Γ (slot (route.entry params r).address))
    (authentic : reserved
      (((Judgment.decoder key params events slot traces).reading traces).axiomPoint r name)) :
    let point := ((Judgment.decoder key params events slot traces).reading traces).axiomPoint r name
    PointStep reserved Γ point (publishPoint Γ point) := by
  let d := Judgment.decoder key params events slot traces
  let read := d.reading traces
  let point := read.axiomPoint r name
  change PointStep reserved Γ point (publishPoint Γ point)
  have premises := Point.Axiom.premises_of_provider inventory
    (Judgment.Routing.of_batch batch judgments ranks) member provider admission
  have address := Address.read_slot (fields := L.cols r.cur 22 23) batch premises.slot
  have sameAddress : Address.read traces (cell r.cur 21) = (route.entry params r).address :=
    address.trans (premises.address.symm.trans (Point.Axiom.provider_address provider admission).symm)
  have freshPoint : Fresh Γ point.index := by
    change Fresh Γ (slot (Address.read traces (cell r.cur 21)))
    rwa [sameAddress]
  have agrees : d.Agrees traces events := Arrays.agrees batch levels arrays d
  have typeClosed := Point.Axiom.type_closed slots expressions batch agrees premises
  obtain ⟨_, trace, j, found⟩ := batch.lookupExpr (id := cell r.cur 52)
    (fields := L.cols r.cur 53 8) premises.sort
  have kind := Option.some.inj (fields_cell (offset := 0) found (by change 0 < 8; decide))
  have level := Option.some.inj (fields_cell (offset := 1) found (by change 1 < 8; decide))
  change cell r.cur 54 = cell (frameAt trace #[] j).cur 10 at level
  have readSort := batch.read_sort d found (kind.symm.trans premises.sortKind)
  rw [← level, premises.sortLevel] at readSort
  refine .admit freshPoint authentic typeClosed (read.level (cell r.cur 45))
    ⟨_, ih.check premises.typeCheck.1 premises.typeCheck.2, ?_⟩ ?_ ?_
  · change Reduces Γ (readExpr d traces (cell r.cur 1)) (.sort (d.readLevel (cell r.cur 45)))
    rw [← readSort]
    rcases premises.typeReduction with ⟨_, same⟩ | ⟨_, _, lt, reduced⟩
    · exact .inl (congrArg read.expr same)
    · exact .inr (ih.red lt reduced)
  · intro body eq
    change none = some body at eq
    contradiction
  · intro proof eq
    change PointValue.axiomDecl = .theoremDecl proof at eq
    contradiction

end VLean.K.ExportCore
