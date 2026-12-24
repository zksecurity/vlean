import Proof.K.Slot.Reserved.Setup
import Proof.K.History.Retained
import Proof.K.Privacy.Inventory
import Proof.K.RecItem.Local
import Proof.K.Slot.Kind.Live
import Proof.K.Slot.Kind.Point
import Proof.K.History.Schedule
import Proof.K.Point.QuotientKind
import Proof.K.Expressions.Closure

/-! Interpretation in one history. The local readers depend on the batch,
while the assignment of addresses and the oracle log are shared by every
batch. Only package types require a separate publication argument. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl EndToEnd Core.Admission
open Core.Families (Context)
open J0.Encoding (logOf)
open Judgment (references decoder)
open ExportCore (Route ProviderRow)

structure Layout (key : OracleCircuit) : Prop where
  keys : KeyChecks key
  core : ExportCore.checkInventory key = true
  importKinds : Slot.Kind.checkImports key = true
  grouped : ExportCore.checkBlockAddresses key = true
  groupedSlots : Slot.Kind.checkGroupedSlots key = true
  groupedExports : GroupedExport.checkInventory key = true
  quotientRows : Point.Quotient.checkInventory key = true
  stores : Stores.checkInventory key = true
  exprSlots : AxiomSets.Expression.checkInventory key = true
  privacy : Privacy.checkInventory key = true
  items : RecItem.checkInventory key = true
  points : Point.Checks key
  terms : Point.checkTermReads key = true
  addresses : Point.checkAddresses key = true
  stages : Slot.Staged.checkInventory key = true
  judgments : Judgment.Inventory key

structure Setup (params : Array F) (log : J0.Log) : Prop where
  replay : ∃ arena, ExportCore.SetupReplay arena params log
  pins : NatOp.Pins params
  good : ¬J0.Bad log
  functional : J0.Functional log
  reserved : Slot.Reserved.Pins params

attribute [local irreducible] K.setupParams

theorem Setup.of_run {params : Array F} {p : Equiv.Perm Block} {seen start finish : Finset Block}
    (run : (some params, finish) ∈ support ((simulateQ (forward p) K.setupParams).run start))
    (le : finish ⊆ seen) (good : ¬J0.Bad (logOf p seen)) : Setup params (logOf p seen) :=
  ⟨ExportCore.setupReplay_of_mem_support run le, NatOp.pins_of_mem_support run, good,
    J0.functional_logOf p seen, Slot.Reserved.pins_of_mem_support run⟩

/-- Only the rows and their logged compressions are needed once imports
have been routed by the schedule. -/
structure Batch (key : OracleCircuit) (params : Array F) (log : J0.Log) where
  w : Witness
  events : List Event
  evaluated : Expressions.Batch key params w.publicValues w.heights w.traces events
  logged : UnitCompressLogged log events
  producers : ImportsBacked log (Produced key params log) events

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} {limit : Nat}

namespace Batch

variable (b : Batch key params log) (ids : Assignment)

noncomputable abbrev localReader := decoder key params b.events ids.slot b.w.traces
noncomputable abbrev reading := (b.localReader ids).reading b.w.traces

abbrev Earlier (ds : List Declaration) (limit : Nat) :=
  Point.InPrefix key params b.events (b.reading ids) ds limit

/-- Changing observations at unpublished slots does not change the
checked types that an already completed block provides. -/
def Blocks (Γ : Context) (limit : Nat) :=
  ∀ {Δ : Context}, Δ.1.constType = Γ.1.constType →
  Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids)
    Δ log limit (fun i => i ∈ [211,212,213,214,242])

end Batch
end VLean.K.History
