import Proof.J0.AddressHeader
import Proof.K.Family.Relative.Term
import Proof.K.Family.RuleFields
import Proof.K.Family.Parent.Interface

/-! The slot that a reference names.

A reference that holds coordinates comes from a request on bus 132. A row that
publishes the slot at these coordinates answers it, and the address of the slot
opens to the coordinates and to the root of the block. Any other reference is the
address itself. So the digest of a reference and the root of the block determine
the address.

`Root` lists the roots that members of the rank commit to. That every member of a
rank has one root is not proved here. All of them contain one interface
root. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions ExportCore
open Slot.FamilyIds (Coords)
open RuleFields (Reference)
open Slot.CtorPositions (absorb_functional)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces traces' : List (Option Trace)} {events events' : List Event}
  {log : Log} {arena : Nat → Vector F 8} {q q' id id' : F} {at_ at' : Coords} {bound bound' : Digest}

/-- The batch asks for the coordinates of the slot at the rank `q`. The address of
the slot opens to these coordinates and to `bound`, which holds the interface
root of the rank. -/
structure Bound (traces : List (Option Trace)) (events : List Event) (log : Log) (q id : F) (at_ : Coords)
    (bound : Digest) : Prop where
  asked : ((132, [q, id, at_.1, at_.2.1, at_.2.2]), (1 : F)) ∈ events
  root : ∃ block interfaces : Digest, ((139, q :: interfaces), (1 : F)) ∈ events ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound
  address : Absorb log zero [address![54, at_.1, at_.2.1, at_.2.2], bound] (Address.read traces id)

/-- A member that the batch publishes at the rank `q` commits to this root. -/
def Root (traces : List (Option Trace)) (events : List Event) (log : Log) (q : F) (bound : Digest) : Prop :=
  ∃ id at_, Bound traces events log q id at_ bound

/-- Every request for coordinates names a published member. -/
theorem bound_of_request (batch : Batch key params pvs heights traces events)
    (rules : RuleFields.checkInventory key = true) (members : Slot.FamilyIds.checkInventory key = true)
    (sealed : Family.Seal.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (asked : ((132, [q, id, at_.1, at_.2.1, at_.2.2]), (1 : F)) ∈ events) :
    ∃ bound, Bound traces events log q id at_ bound := by
  obtain ⟨p, a, r, out, published⟩ := RuleFields.published_of_request batch members asked
  obtain ⟨block, interfaces, bound, request, root, address⟩ :=
    published.opens batch rules sealed privacy replay compress
  exact ⟨bound, asked, ⟨block, interfaces, request, root⟩, address⟩

/-- Slots with one address have one root and the same coordinates. The slots may
belong to different batches. -/
theorem Bound.eq (good : ¬Bad log) (h : Bound traces events log q id at_ bound)
    (h' : Bound traces' events' log q' id' at' bound')
    (same : Address.read traces id = Address.read traces' id') : at_ = at' ∧ bound = bound' := by
  have other := h'.address
  rw [← same] at other
  have eq := (blocks_of_absorb good h.address).symm.trans (blocks_of_absorb good other)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨role, i, j⟩, root⟩ := eq
  exact ⟨Prod.ext role (Prod.ext i j), root⟩

/-- The roots of one rank hold one interface root. So they are equal if their
structural roots are equal. -/
theorem Root.interfaces (batch : Batch key params pvs heights traces events)
    (checked : Parent.checkInterface key = true) (header : Nested.Header.checkInventory key = true)
    (h : Root traces events log q bound) (h' : Root traces events log q bound') :
    ∃ block block' interfaces : Digest, ((139, q :: interfaces), (1 : F)) ∈ events ∧
      Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound ∧
      Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block', interfaces] bound' := by
  obtain ⟨_, _, _, ⟨block, interfaces, sent, opened⟩, _⟩ := h
  obtain ⟨_, _, _, ⟨block', interfaces', sent', opened'⟩, _⟩ := h'
  cases Parent.interface_unique batch checked header sent sent'
  exact ⟨block, block', interfaces, sent, opened, opened'⟩

/-- A reference is the hash of the coordinates of a published member of the rank,
or the address of a slot of another rank. -/
theorem reference_cases (batch : Batch key params pvs heights traces events)
    (rules : RuleFields.checkInventory key = true) (members : Slot.FamilyIds.checkInventory key = true)
    (sealed : Family.Seal.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) {ref : Digest}
    (h : Reference traces events log q id ref) :
    (∃ at_ bound, Bound traces events log q id at_ bound ∧
        Absorb log zero [[60, at_.1, at_.2.1, at_.2.2, 0, 0, 0, 0]] ref) ∨
      (ref = Address.read traces id ∧ ∃ kind tail, ((7, id :: kind :: tail), (1 : F)) ∈ events) := by
  obtain ⟨kind, universes, ty, value, hasValue, ax, rank, rest, record, cases⟩ := h
  rcases cases with ⟨_, role, i, j, asked, hash⟩ | ⟨_, eq⟩
  · obtain ⟨bound, root⟩ := bound_of_request (at_ := (role, i, j)) batch rules members sealed privacy replay
      compress asked
    exact .inl ⟨(role, i, j), bound, root, hash⟩
  · exact .inr ⟨eq, kind, _, record⟩

/-- Two published members with one reference and one root have one address. -/
theorem Bound.address_eq (good : ¬Bad log) (functional : Functional log) {ref : Digest}
    (h : Bound traces events log q id at_ bound) (h' : Bound traces' events' log q' id' at' bound)
    (hash : Absorb log zero [[60, at_.1, at_.2.1, at_.2.2, 0, 0, 0, 0]] ref)
    (hash' : Absorb log zero [[60, at'.1, at'.2.1, at'.2.2, 0, 0, 0, 0]] ref) :
    Address.read traces id = Address.read traces' id' := by
  obtain ⟨role, i, j⟩ := RuleFields.local_reference_unique good hash hash'
  have address := h.address
  rw [role, i, j] at address
  exact absorb_functional functional address h'.address

end VLean.K.Family.Relative
