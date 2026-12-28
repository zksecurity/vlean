import Proof.K.Expressions.Reading
import Proof.K.Slot

/-! The shared store interpretation discharges the slot proof's reading
hypothesis, including its 28-bit bound on the universe parameter index. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd Expressions
open Core.Families (Closed)

variable {key : OracleCircuit} {params : Array F} {events : List Event}

theorem CheckedBatch.expressionBatch {p : Equiv.Perm Block} {seen : Finset Block}
    {w : Witness} {imports exports : Digest} {trace : Trace}
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (check : KeyChecks key) (stores : Stores.checkInventory key = true) :
    Expressions.Batch key params w.publicValues w.heights w.traces events := by
  refine ⟨check.decoded, stores, batch.evaluation, _, batch.balance, ?_⟩
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact check.compressBus

variable {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
  {d : Decoders}

theorem Expressions.Batch.slotReading (batch : Batch key params pvs heights traces events)
    (checked : Expressions.checkInventory key = true) (agrees : d.Agrees traces events) :
    Slot.ExprReading events (fun i e => readExpr d traces i = e) := by
  intro id kind x y z lbr fvb lpb ax e sent eq
  subst e
  obtain ⟨hl, hf, hp, small⟩ := batch.unit_attributes checked agrees sent
  exact ⟨hl.symm, hf.symm, hp.symm, small⟩

theorem Point.TheoremAdmissionRequests.closed {r : Frame}
    (requests : Point.TheoremAdmissionRequests r events)
    (batch : Batch key params pvs heights traces events)
    (slots : Slot.checkInventory key = true)
    (exprs : Expressions.checkInventory key = true) (agrees : d.Agrees traces events) :
    Closed (cell r.cur 32).val (readExpr d traces (cell r.cur 33)) ∧
    Closed (cell r.cur 32).val (readExpr d traces (cell r.cur 34)) := by
  obtain ⟨_, balance, external⟩ := batch.balance
  obtain ⟨ty, proof⟩ := Slot.theorem_slot_closed
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 slots batch.evaluation balance external
    batch.bounds (batch.slotReading exprs agrees) requests.slot requests.hasValue
  exact ⟨ty _ rfl, proof _ rfl⟩

end VLean.K
