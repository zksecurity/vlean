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
  stores : Stores.checkInventory key = true
  points : Point.Checks key
  terms : Point.checkTermReads key = true
  addresses : Point.checkAddresses key = true
  stages : Slot.Staged.checkInventory key = true
  judgments : Judgment.Inventory key

structure Setup (params : Array F) (log : J0.Log) : Prop where
  replay : ∃ arena, ExportCore.SetupReplay arena params log
  pins : NatOp.Pins params
  good : ¬J0.Bad log

attribute [local irreducible] K.setupParams

theorem Setup.of_run {params : Array F} {p : Equiv.Perm Block} {seen start finish : Finset Block}
    (run : (some params, finish) ∈ support ((simulateQ (forward p) K.setupParams).run start))
    (le : finish ⊆ seen) (good : ¬J0.Bad (logOf p seen)) : Setup params (logOf p seen) :=
  ⟨ExportCore.setupReplay_of_mem_support run le, NatOp.pins_of_mem_support run, good⟩

/-- Only the rows and their logged compressions are needed once imports
have been routed by the schedule. -/
structure Batch (key : OracleCircuit) (params : Array F) (log : J0.Log) where
  w : Witness
  events : List Event
  evaluated : Expressions.Batch key params w.publicValues w.heights w.traces events
  logged : UnitCompressLogged log events

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} {limit : Nat}

namespace Batch

variable (b : Batch key params log) (ids : Assignment)

noncomputable abbrev localReader := decoder key params b.events ids.slot b.w.traces
noncomputable abbrev reading := (b.localReader ids).reading b.w.traces

abbrev Earlier (ds : List Declaration) (limit : Nat) :=
  Point.InPrefix key params b.events (b.reading ids) ds limit

abbrev Blocks (Γ : Context) (limit : Nat) :=
  Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids)
    Γ log limit (fun i => i ∈ [211,212,213,214,242])

/-- Remaining observations about the declaration tables and the rule
cases that still need to be interpreted in the rank induction. -/
structure Reads (Γ : Context) (limit : Nat) : Prop where
  eager : ∀ {i address}, ((28, i :: address), (1 : F)) ∈ b.events →
    Γ.1.eagerReduce (ids.slot address) = true → address = ExportCore.paramDigest params 912
  pins : Judgment.LiteralTyping.Pins params (references log ids.slot) Γ.1
  arithmetic : Judgment.Arithmetic.Pins params (references log ids.slot) Γ.1
  helpers : Judgment.Arithmetic.Helpers (b.localReader ids) b.w.traces b.events
  quotPins : Judgment.Quotient.Pins params (references log ids.slot) Γ.1
  primitives : NatOp.AddressAgrees params ids.slot Γ.1 b.w.traces
  declarations : Judgment.Stuck.ReadsDeclarations Γ (b.localReader ids) b.events
  universes : Judgment.RedProj.ReadsUniverseCount Γ.2.toDeclarations (b.localReader ids) b.events
  ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ b.events →
    Γ.1.kind ((b.localReader ids).slot i) = .ctorSlot → kind = 5
  kinds : Judgment.Equality.SlotKinds Γ.1 (b.localReader ids) b.events
  recursors : Judgment.Iota.ReadsRules Γ (b.localReader ids) b.w.traces b.events
  rules : Judgment.Remaining key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ limit

theorem store (layout : Layout key) (setup : Setup params log) :
    Judgment.StoreFacts (b.localReader ids) (references log ids.slot) log b.w.traces b.events := by
  obtain ⟨_, replay⟩ := setup.replay
  exact Judgment.storeFacts_of_batch layout.judgments b.evaluated replay b.logged setup.good ids.slot

theorem below (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds limit) (packages : b.Blocks ids Γ limit)
    (reads : b.Reads ids Γ limit) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ limit := by
  obtain ⟨_, replay⟩ := setup.replay
  have types := @FamilySoundness.NestedPublicContextFold.admits_slotType _ _ ok.reaches
  exact (Judgment.judgments_of_batch layout.keys layout.core layout.judgments b.evaluated
    replay b.logged setup.good (b.store ids layout setup) (imports (List.suffix_refl _) ok)
    reads.eager reads.pins reads.arithmetic reads.helpers reads.quotPins (Point.quotientKinds ok.reaches)
    ⟨b.localReader ids, rfl⟩ (Judgment.LiteralTyping.ReadsSlotType.of_published types) setup.pins reads.primitives
    reads.declarations reads.universes reads.ctor reads.kinds reads.recursors
    (Point.InPrefix.localTypes points ok.reaches layout.points layout.stages b.evaluated packages)
    (Point.InPrefix.localValues points ok.reaches) reads.rules).1

theorem fact {route : Route} {a : Air} {r : Frame} {out : List Event}
    {bus : Nat} {index : F} {core : J0.Digest}
    (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [37,39,41,43,45])
    (rows : Point.Below key params b.w.publicValues b.w.traces b.events
      (b.reading ids) Γ (2 ^ 28)) :
    Backed log (Judgment.EntryMeaning Γ (references log ids.slot) log) core := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  have store := b.store ids layout setup
  have operands : Judgment.ReadsOperands (b.reading ids)
      (Expressions.readDigest log (references log ids.slot)) b.events :=
    OpenExpr.readsOperands b.evaluated inv.openRows inv.expressions inv.hashes
      inv.owners (OpenExpr.seeds_of_replay replay) b.logged store.agrees setup.good store.external
  have routing := Judgment.Routing.of_batch b.evaluated inv.judgments inv.ranks
  exact ⟨_, provider.core_hash seed b.logged, Judgment.entryMeaning_of_fact layout.keys
    inv.boundary inv.levelFact member provider selected replay b.logged setup.good
    (fun _ exp => exp.of_rows setup.good operands routing rows)⟩

end Batch
end VLean.K.History
