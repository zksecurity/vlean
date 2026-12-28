import Proof.K.History.Evidence.RuleImport
import Proof.K.History.Evidence.RuleLocal
import Proof.K.History.Backing

/-! Follow an imported rule to a batch that knows the producers of its
own imports. This lets a rule refer to earlier families using the same
assignment of addresses as the consuming batch. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore EndToEnd Core.Admission TermAdmission
open Core.Families (Context)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {events : List Event}

theorem HasProducer.produced {e : Entry} (h : HasProducer key params log e) :
    Produced key params log e := by
  obtain ⟨b, route, a, r, out, bus, occurrence, core, mem, provider, eq⟩ := h
  exact ⟨b.w, b.events, route, a, r, out, bus, occurrence, core,
    b.evaluated, b.logged, mem, provider, eq⟩

theorem produced_of_backed (imports : ImportsBacked log (HasProducer key params log) events) :
    ImportsBacked log (Produced key params log) events := by
  have weaken : ∀ {d}, Backed log (HasProducer key params log) d →
      Backed log (Produced key params log) d := by
    rintro d ⟨e, opening, h⟩
    exact ⟨e, opening, h.produced⟩
  exact ⟨fun _ h => weaken (imports.1 _ h), fun _ h => weaken (imports.2 _ h)⟩

theorem preservesProducer (layout : Layout key) (setup : Setup params log) :
    PreservesEntries key params log (HasProducer key params log) := by
  intro imports exports heights traces events boundary eval balanced external logged prior core req
  obtain ⟨_, replay⟩ := setup.replay
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  let w : Witness := ⟨heights, kernelPVs imports exports, traces, [], []⟩
  let b : Batch key params log := ⟨w, events, ⟨layout.keys.decoded, layout.stores,
    eval, boundary, balanced, external⟩, logged, produced_of_backed prior⟩
  have serve (bus : Nat) (i : F) (kind : bus = 45 ∨ bus = 120)
      (sent : ((bus, i :: core), (1 : F)) ∈ events) :
      Backed log (HasProducer key params log) core := by
    obtain ⟨route, a, r, out, mem, provider⟩ :=
      ExportCore.provider_of_request layout.keys.decoded layout.core eval balanced external kind sent
    exact ⟨_, provider.core_hash seed logged, b, route, a, r, out, bus, i, core, mem, provider, rfl⟩
  rcases req with ⟨i, sent⟩ | ⟨i, sent⟩
  · exact serve _ i (.inl rfl) sent
  · exact serve _ i (.inr rfl) sent

namespace Batch
variable (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
  (backed : Backing key params log b.events)
include layout setup backed

theorem hasProducer {e : Entry} (h : b.ImportedHere ids Γ e) : HasProducer key params log e := by
  have prior := backed (preservesProducer layout setup)
  obtain ⟨_, _, msg, sent | sent, opened⟩ := h
  · exact (prior.1 msg sent).read setup.good opened
  · exact (prior.2 msg sent).read setup.good opened

theorem imported_item (checks : Family.Common.Checks key)
    (plans : RuleImport.checkInventory key = true)
    (publication : Nested.Publication.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (rows : RuleHistory key params log ids ds)
    {recAddress : J0.Digest} {index : Nat} {digest : J0.Digest} {count : F}
    {address hash : J0.Digest} {rhs : VLean.Expr}
    (item : RecItem.Imported log (b.ImportedHere ids Γ) recAddress index digest)
    (opening : RecItem.Opens log count address hash digest)
    (expr : Expressions.Reads log (Judgment.references log ids.slot) hash rhs)
    (typed : HasType Γ (ids.slot recAddress)) :
    Γ.2.recItem (ids.slot recAddress) index count.val (ids.slot address) rhs := by
  obtain ⟨e, imported, rest⟩ := item.entry
  have source : RecItem.Imported log (HasProducer key params log) recAddress index digest :=
    ⟨e, b.hasProducer layout setup backed imported, rest⟩
  obtain ⟨other, recursor, j, rfl, rfl, local_⟩ :=
    RuleImport.local_of_imported layout setup plans publication source
  exact other.local_item layout setup checks ok rows local_ opening expr typed

end Batch
end VLean.K.History
