import Proof.K.History.PackageKinds
import Proof.K.History.PointKinds
import Proof.K.History.PublishedPins
import Proof.EndToEnd.Readback.Assignment

/-! The shared name assignment and the current admitted prefix determine
the literal, arithmetic, quotient and eager reduction observations. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl EndToEnd Core.Admission
open Core.Families (Context)
open Judgment (references decoder)
open ExportCore (Route ProviderRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} {limit : Nat}
  (b : Batch key params log) (ids : Assignment)

/-- Remaining observations about the declaration tables and the rule
cases that still need to be interpreted in the rank induction. -/
structure Reads (Γ : Context) (limit : Nat) : Prop where
  names : EndToEnd.Pins.Named params ids
  helpers : Judgment.Arithmetic.Operations (b.localReader ids) b.w.traces b.events
  declarations : Judgment.Stuck.ReadsDeclarations Γ (b.localReader ids) b.events
  universes : Judgment.RedProj.ReadsUniverseCount Γ.2.toDeclarations (b.localReader ids) b.events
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
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have pin := reads.names
  have primitive := reads.names.primitive
  have literals := ok.pins_of_names (params := params) (pin 0) (pin 1) (pin 2) (pin 5)
    (pin 6) (pin 7) (pin 8) (pin 9) (pin 10)
  have quotient := ok.quotPins_of_names (params := params) (pin 28) (pin 29) (pin 30)
  have arithmetic := ok.arithmetic_of_names (params := params) (pin 3) (pin 4) primitive
  exact (Judgment.judgments_of_batch layout.keys layout.core layout.judgments b.evaluated
    replay b.logged setup.good (b.store ids layout setup) (imports (List.suffix_refl _) ok)
    (eager_of_name (b := b) ok (pin 12)) literals arithmetic reads.helpers quotient (Point.quotientKinds ok.reaches)
    ⟨b.localReader ids, rfl⟩ (Judgment.LiteralTyping.ReadsSlotType.of_published types) setup.pins
    ⟨ok.primitive_of_names primitive, b.eliminator_kind layout setup ok⟩
    reads.declarations reads.universes (b.constructor_kind layout setup ok)
    (b.slotKinds layout setup ok layout.importKinds layout.grouped) reads.recursors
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

end VLean.K.History.Batch
