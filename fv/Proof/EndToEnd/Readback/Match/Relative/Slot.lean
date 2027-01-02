import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Records.Types
import Proof.K.History.Stage.DirectTypes.Root

/-! The slot of a reference inside a block.

The interface of a block names its own members by coordinates under tag 60, and
any other slot by its address. With the bound root of the block, coordinates
determine one address under tag 54. `relativeSlot` returns the slot of this
address, so the ordinary log decoder can read a digest that is relative to the
block.

- `relativeSlot_local` and `relativeSlot_other` are the two cases.
- `relativeSlot_refers`: a reference at a rank of a batch has the slot that it
  names there, if the rank publishes a member under the bound root.
- `reads_relative`: so a request on bus 136 at this rank reads as the term of
  the batch. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Swirl J0 K K.Expressions
open K.History (Assignment Batch Layout)
open K.History.Batch (PackageChecks)
open K.Family.Relative (Bound Refers)
open K.Slot.CtorPositions (absorb_functional)
open private reads_of_relative from Proof.EndToEnd.Readback.Permissions.Records.Types

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {slot : J0.Digest → Nat}
  {bound ref address d : J0.Digest}

/-- The reference and the address open to the same coordinates, the address under
the bound root. -/
def Locates (log : J0.Log) (bound ref address : J0.Digest) : Prop :=
  ∃ role i j : F, Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] ref ∧
    Absorb log J0.zero [address![54, role, i, j], bound] address

/-- The slot that a reference means in a block with this bound root. -/
noncomputable def relativeSlot (log : J0.Log) (slot : J0.Digest → Nat) (bound ref : J0.Digest) : Nat := by
  classical
  exact if h : ∃ address, Locates log bound ref address then slot h.choose else slot ref

/-- Coordinates of a member under the bound root mean the slot of this member. -/
theorem relativeSlot_local (good : ¬Bad log) (functional : Functional log) {role i j : F}
    (hash : Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] ref)
    (opened : Absorb log J0.zero [address![54, role, i, j], bound] address) :
    relativeSlot log slot bound ref = slot address := by
  have found : ∃ address, Locates log bound ref address := ⟨_, _, _, _, hash, opened⟩
  rw [relativeSlot, dite_eq_left found]
  obtain ⟨_, _, _, hash', opened'⟩ := found.choose_spec
  obtain ⟨rfl, rfl, rfl⟩ := K.Family.RuleFields.local_reference_unique good hash hash'
  exact congrArg slot (absorb_functional functional opened' opened)

/-- A reference that is not a hash of coordinates means its own slot. -/
theorem relativeSlot_other
    (other : ∀ role i j : F, ¬Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] ref) :
    relativeSlot log slot bound ref = slot ref := by
  rw [relativeSlot, dite_eq_right]
  rintro ⟨_, _, _, _, hash, _⟩
  exact other _ _ _ hash

/-- A reference at the rank `q` has the slot that it names in the batch. -/
theorem relativeSlot_refers (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key) {ids : Assignment}
    {at_ : K.Slot.FamilyIds.Coords} {q id : F} {n : Nat}
    (own : Bound b.w.traces b.events log q id at_ bound)
    (refers : Refers ids.slot b.w.traces b.events log q ref n) :
    relativeSlot log ids.slot bound ref = n := by
  obtain ⟨_, replay⟩ := setup.replay
  have relative := checks.common.relative
  obtain ⟨_, reference, rfl⟩ := refers
  rcases K.Family.Relative.reference_cases b.evaluated relative.rules relative.members relative.sealed
      layout.privacy replay b.logged reference
    with ⟨_, _, other, hash⟩ | ⟨rfl, _, _, record⟩
  · obtain rfl := K.Family.Common.common_self b layout setup checks.common q ⟨_, _, own⟩ ⟨_, _, other⟩
    exact relativeSlot_local setup.good setup.functional hash other.address
  · exact relativeSlot_other fun _ _ _ => K.Family.Relative.address_not_local b layout setup record

/-- The digest that a batch requests on bus 136 at the rank `q` reads as the term
of the batch, for the slots under the bound root of this rank. -/
theorem reads_relative (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key) (ids : Assignment)
    {at_ : K.Slot.FamilyIds.Coords} {q id e : F}
    (own : Bound b.w.traces b.events log q id at_ bound)
    (sent : ((136, q :: e :: d), (1 : F)) ∈ b.events) :
    Reads log (K.Judgment.references log (relativeSlot log ids.slot bound)) d
      (readExpr (b.localReader ids) b.w.traces e) :=
  reads_of_relative setup.good (K.Family.Relative.term_reads b layout setup checks.terms ids sent)
    (relativeSlot_refers b layout setup checks own)

/-- A published member at an address that opens under a bound root has this
bound root. -/
theorem bound_root {traces : List (Option Trace)} {events : List Event}
    {at_ : K.Slot.FamilyIds.Coords} {q id : F} {bound' : J0.Digest} (good : ¬Bad log)
    (own : Bound traces events log q id at_ bound') (same : Address.read traces id = address)
    (under : K.History.Reuse.UnderRoot log bound address) : bound' = bound :=
  K.History.Reuse.UnderRoot.eq good ⟨_, _, _, same ▸ own.address⟩ under

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.relativeSlot_local
#print axioms VLean.EndToEnd.Match.relativeSlot_other
#print axioms VLean.EndToEnd.Match.relativeSlot_refers
#print axioms VLean.EndToEnd.Match.reads_relative
