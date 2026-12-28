import Proof.K.Slot.FamilyIds
import Proof.K.Slot.ImportArity

/-! The address of a member determines its universe count.

The address opens to one interface in the interface root of the block, and the
header of this interface has the universe count in the record of the slot. For
a member that the batch declares, the interface rows read the record. For an
imported member, the import checks the count in the record against the header
of the interface that it opens, and the batch that exported the interface
opened it with the count of the member that it declared. The derivations for
the names give both facts, and no declaration history is needed. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open private not_fact from Proof.K.Slot.Kind.Point

/-- The address opens to an interface root, where the interface of the member
has this universe count in its header. -/
def Arity (log : Log) (address : Digest) (u : F) : Prop :=
  ∃ info name, Exposes log address info ∧ Signed log info u name

theorem Arity.eq {log : Log} (good : ¬Bad log) {address : Digest} {u u' : F}
    (h : Arity log address u) (h' : Arity log address u') : u = u' := by
  obtain ⟨_, _, opened, signed⟩ := h
  obtain ⟨_, _, opened', signed'⟩ := h'
  cases opened.eq good opened'
  exact (signed.eq good signed').1

section
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {log : Log} {arena : Nat → Vector F 8}

/-- Every grouped row that declares a member publishes the universe count in
the record of its slot. -/
theorem route_arity (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (listed : route ∈ routes)
    (grouped : route.air ∈ [212, 213, 214, 242]) (mem : a ∈ key.circuit.airs) (airId : a.id = route.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) {kind u : F} {tail : List F}
    (sent : ((7, cell r.cur route.occurrence :: kind :: u :: tail), (1 : F)) ∈ events) :
    Arity log (route.entry params r).address u := by
  obtain ⟨info, opened, signed⟩ := (route_signed batch checked get sealed privacy replay compress listed
    grouped mem airId accepted included live).2 ⟨_, _, sent, rfl⟩
  exact ⟨info, _, opened, signed⟩

end

variable {key : OracleCircuit} {params : Array F} {log : Log} {id kind u : F} {tail : List F}

/-- The address of a slot for an inductive type, a constructor or a recursor
has the universe count in the record of the slot. -/
theorem arity_of_slot (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) (arities : checkImportArities key = true)
    (sent : ((7, id :: kind :: u :: tail), (1 : F)) ∈ b.events) (member : kind ∈ ([4, 5, 6] : List F)) :
    Arity log (Address.read b.w.traces id) u := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  have code := b.code_of_slot layout setup sent
  obtain ⟨_, _, owner⟩ := Slot.Kind.owner b.evaluated inv.owner sent
  obtain ⟨route, a, r, out, address, _, source⟩ :=
    owner.source b.evaluated inv.sources replay b.logged setup.good b.producers
  rw [address] at code ⊢
  rw [← code] at member
  rcases source with ⟨_, src, producer⟩ | ⟨_, src⟩
  · have typed := src.import_opening b.evaluated layout.importKinds arities inv.interfaces inv.quotients
      replay b.logged (RecChain.recChain b.evaluated inv.chains b.logged) sent
    obtain ⟨info, _, name, _, opened, signed, _, inner⟩ :=
      export_signed layout checks.inventory checks.heads checks.sealed replay setup.good setup.functional
        producer member (import_named b.evaluated layout b.logged setup.good src sent (code ▸ member)).1
    rw [(typed.unique setup.good inner).1]
    exact ⟨info, name, opened, signed⟩
  · have grouped := grouped_of_code layout replay setup.good src.active src.member b.logged
      (not_fact src.listed) member
    rw [← src.slot] at sent
    exact route_arity b.evaluated checks.inventory layout.judgments.get checks.sealed layout.privacy
      replay b.logged src.active.listed grouped src.member src.airId src.accepted src.included src.live sent

end VLean.K.Slot.FamilyIds

namespace VLean.K.History.Batch
open Swirl J0 Expressions

/-- Two slots for members with the same address have the same universe count,
also if they are in two batches. -/
theorem member_arity {key key' : OracleCircuit} {params params' : Array F} {log : Log}
    (b : Batch key params log) (b' : Batch key' params' log) (layout : Layout key) (layout' : Layout key')
    (setup : Setup params log) (setup' : Setup params' log)
    (checks : Slot.FamilyIds.Checks key) (checks' : Slot.FamilyIds.Checks key')
    (arities : Slot.checkImportArities key = true) (arities' : Slot.checkImportArities key' = true)
    {i j kind kind' u u' : F} {xs ys : List F}
    (sent : ((7, i :: kind :: u :: xs), (1 : F)) ∈ b.events)
    (sent' : ((7, j :: kind' :: u' :: ys), (1 : F)) ∈ b'.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (member' : kind' ∈ ([4, 5, 6] : List F))
    (same : Address.read b.w.traces i = Address.read b'.w.traces j) : u = u' := by
  have left := Slot.FamilyIds.arity_of_slot b layout setup checks arities sent member
  have right := Slot.FamilyIds.arity_of_slot b' layout' setup' checks' arities' sent' member'
  rw [same] at left
  exact left.eq setup.good right

end VLean.K.History.Batch

#print axioms VLean.K.Slot.FamilyIds.Arity.eq
#print axioms VLean.K.Slot.FamilyIds.route_arity
#print axioms VLean.K.Slot.FamilyIds.arity_of_slot
#print axioms VLean.K.History.Batch.member_arity
