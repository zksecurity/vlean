import Proof.K.Slot.FamilyIds.Import
import Proof.K.History.SlotTests

/-! Two slots of a batch with the same address are the same member.

The address of an inductive type, constructor or recursor commits to the
interface root of its block and to the coordinates of the member. The root
opens to a list of interfaces with one interface for each coordinates, and
that interface holds the name of the member. So the address determines the
name. Every slot of these kinds is public, whether it is declared in the batch
or imported, and the public names of a batch are distinct. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open History (codeAt)
open private not_fact from Proof.K.Slot.Kind.Point

/-- The static checks of the member interfaces that the layout of the history
does not include. -/
structure Checks (key : OracleCircuit) : Prop where
  inventory : checkInventory key = true
  heads : checkHeads key = true
  isPrivate : checkPrivate key = true
  sealed : Family.Seal.checkInventory key = true

variable {key : OracleCircuit} {params : Array F} {log : Log} {id kind : F} {tail : List F}

/-- The slot of a member is public, and its address names it. -/
theorem slot_names (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) (member : kind ∈ ([4, 5, 6] : List F)) :
    PublicNames.PublicRead b.w.traces id (kind :: tail) ∧
      Names log (Address.read b.w.traces id) ((tail.drop 6).take 8) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  have code := b.code_of_slot layout setup sent
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have shape : ∃ universes ty value hasValue ax rank rest,
      tail = universes :: ty :: value :: hasValue :: ax :: rank :: rest :=
    ⟨_, _, _, _, _, _, _, (List.cons.inj found.fieldsEq).2⟩
  obtain ⟨universes, ty, value, hasValue, ax, rank, rest, rfl⟩ := shape
  have owner := owner_of_request b.evaluated inv.owner sent
  obtain ⟨route, a, r, out, address, _, source⟩ :=
    owner.source b.evaluated inv.sources replay b.logged setup.good b.producers
  rw [address] at code ⊢
  rw [← code] at member
  rcases source with ⟨rfl, src, producer⟩ | ⟨_, src⟩
  · obtain ⟨declares, named⟩ := import_named b.evaluated layout b.logged setup.good src sent (code ▸ member)
    exact ⟨import_public b.evaluated checks.isPrivate sent,
      export_names layout checks.inventory checks.heads checks.sealed replay setup.good setup.functional
        producer member declares named⟩
  · have grouped := grouped_of_code layout replay setup.good src.active src.member b.logged
      (not_fact src.listed) member
    have active := src.active
    obtain ⟨isPublic, names⟩ := route_names b.evaluated checks.inventory layout.judgments.get checks.sealed
      layout.privacy replay b.logged active.listed grouped src.member src.airId src.accepted src.included src.live
    rw [src.slot] at isPublic names
    exact ⟨Family.Direct.publicRead b.evaluated layout.privacy sent isPublic, names ⟨_, sent, rfl⟩⟩

end VLean.K.Slot.FamilyIds

namespace VLean.K.History.Batch
open Swirl J0

variable {key : OracleCircuit} {params : Array F} {log : Log}

/-- Two slots for inductive types, two for constructors or two for recursors
are one slot if they have the same address. -/
theorem familyIds (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (names : Slot.PublicNames.checkInventory key = true) (checks : Slot.FamilyIds.Checks key) :
    b.FamilyIds := by
  intro i j code xs ys member left right same
  obtain ⟨leftPublic, leftName⟩ := Slot.FamilyIds.slot_names b layout setup checks left member
  obtain ⟨rightPublic, rightName⟩ := Slot.FamilyIds.slot_names b layout setup checks right member
  rw [same] at leftName
  exact Slot.PublicNames.public_reads_same_id b.evaluated names leftPublic rightPublic
    (leftName.eq setup.good rightName)

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.familyIds
