import Proof.J0.AddressHeader
import Proof.K.Slot.CtorPositions.Row
import Proof.K.History.Addresses
import Proof.K.Nested.View.Collections
import Proof.K.Nested.Formation.Distinct.Positions
import Proof.J0.Functional
import Mathlib.Data.Nat.Find

/-! The constructor table of a batch.

Every constructor-owner request `[ctor, former, ordinal]` of a batch is answered by
a row of AIR 226. The row opens the address of the former to a member index and a
block root, and the address of the constructor to the same member index, the
ordinal and the same root. In a log without collisions the address of the former
fixes the member index and the root. The log is functional, so these and the
ordinal fix the address of the constructor.

Hence the requests of a batch define, for each former index, one constructor index
at each requested ordinal. This is `View.CtorPositions` for the table `table`.
Slot identifiers are compared only through their addresses, and nothing is assumed
of the types in the table. -/

set_option autoImplicit false
namespace VLean.K.Slot.CtorPositions
open Swirl J0 Expressions
open Core.Families (Constant Position)
open K.Nested (View.CtorPositions)
open K.Nested.Formation.Distinct (Located)

variable {key : OracleCircuit} {params : Array F} {traces : List (Option Trace)}
  {events : List Event} {log : Log} {kid parent j kid' parent' : F}

/-! ## One constructor address for each former address and ordinal -/

/-- A functional log gives one result for each start state and block list. -/
theorem absorb_functional (functional : Functional log) {start x y : Digest} {bs : List Digest}
    (left : Absorb log start bs x) (right : Absorb log start bs y) : x = y := by
  induction left with
  | done => cases right; rfl
  | step call _ ih =>
    cases right with
    | step other rest =>
      have same := functional _ call _ other rfl rfl
      dsimp only at same
      subst same
      exact ih rest

/-- Two requests at the same ordinal whose formers have one address name
constructors with one address. The slot identifiers may differ. -/
theorem Owner.child_unique (good : ¬Bad log) (functional : Functional log)
    (left : Owner log traces events kid parent j) (right : Owner log traces events kid' parent' j)
    (same : Address.read traces parent = Address.read traces parent') :
    Address.read traces kid = Address.read traces kid' := by
  obtain ⟨member, root, _, _, former, ctor⟩ := left.opened
  obtain ⟨member', root', _, _, former', ctor'⟩ := right.opened
  rw [← same] at former'
  have eq := (blocks_of_absorb good former).symm.trans (blocks_of_absorb good former')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact absorb_functional functional ctor ctor'

private theorem ofNat_val (x : F) : ofNat x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- The two addresses of a request are located at the former and at the
constructor position of one member, for any assignment of indices to addresses. -/
theorem Owner.located (slot : Digest → Nat) (owner : Owner log traces events kid parent j) :
    ∃ member, Located log slot (slot (Address.read traces parent)) (.former member) ∧
      Located log slot (slot (Address.read traces kid)) (.ctor member j.val) := by
  obtain ⟨member, root, _, _, former, ctor⟩ := owner.opened
  refine ⟨member.val, ⟨member.isLt, Nat.succ_pos _, _, rfl, root, ?_⟩,
    ⟨member.isLt, j.isLt, _, rfl, root, ?_⟩⟩
  · change Absorb log zero [address![54, ofNat 0, ofNat member.val, ofNat 0], root] _
    rw [ofNat_val]
    exact former
  · change Absorb log zero [address![54, ofNat 1, ofNat member.val, ofNat j.val], root] _
    rw [ofNat_val, ofNat_val]
    exact ctor

/-! ## The table -/

/-- A request at the parent index `n` and the ordinal `i`. -/
def Requested (events : List Event) (slot : F → Nat) (n i : Nat) (kid : F) : Prop :=
  ∃ parent j, ((86, [kid, parent, j]), (1 : F)) ∈ events ∧ slot parent = n ∧ j.val = i

private theorem bounded (events : List Event) (slot : F → Nat) (n : Nat) :
    ∃ size, ∀ i kid, Requested events slot n i kid → i < size :=
  ⟨2013265921, fun _ _ ⟨_, j, _, _, at_⟩ => at_ ▸ j.isLt⟩

/-- The least number above every ordinal requested at the parent index `n`. -/
noncomputable def size (events : List Event) (slot : F → Nat) (n : Nat) : Nat := by
  classical
  exact Nat.find (bounded events slot n)

/-- The index of a constructor requested at the parent index `n` and the ordinal
`i`, and zero when there is no such request. -/
noncomputable def childAt (events : List Event) (slot : F → Nat) (n i : Nat) : Nat := by
  classical
  exact if h : ∃ kid, Requested events slot n i kid then slot h.choose else 0

/-- The constructor list read from the requests of a batch. The name and the type
of an entry are not read. -/
noncomputable def table (events : List Event) (slot : F → Nat) (n : Nat) : List Constant :=
  (List.range (size events slot n)).map fun i => ⟨childAt events slot n i, .anonymous, .bvar 0⟩

theorem table_length (events : List Event) (slot : F → Nat) (n : Nat) :
    (table events slot n).length = size events slot n := by
  simp [table]

/-- No list is longer than the field order, and a parent index without a request
has the empty list. -/
theorem size_le_of_bound {slot : F → Nat} {n bound : Nat}
    (below : ∀ i kid, Requested events slot n i kid → i < bound) : size events slot n ≤ bound := by
  classical
  exact Nat.find_min' (bounded events slot n) below

theorem requested_lt_size {slot : F → Nat} {n i : Nat} {kid : F}
    (request : Requested events slot n i kid) : i < size events slot n := by
  classical
  exact Nat.find_spec (bounded events slot n) i kid request

/-- Requests that agree on the index of the former and on the ordinal agree on the
index of the constructor. Then the table has the requested constructor at each
requested position. -/
theorem positions_of_unique {d : Decoders}
    (unique : ∀ {kid parent j kid' parent'}, ((86, [kid, parent, j]), (1 : F)) ∈ events →
      ((86, [kid', parent', j]), (1 : F)) ∈ events → d.slot parent = d.slot parent' →
      d.slot kid = d.slot kid') :
    View.CtorPositions events d (table events d.slot) := by
  intro kid parent j sent
  have request : Requested events d.slot (d.slot parent) j.val kid := ⟨parent, j, sent, rfl, rfl⟩
  have found : ∃ kid, Requested events d.slot (d.slot parent) j.val kid := ⟨kid, request⟩
  refine ⟨⟨childAt events d.slot (d.slot parent) j.val, .anonymous, .bvar 0⟩, ?_, ?_⟩
  · unfold table
    rw [List.getElem?_map, List.getElem?_range (requested_lt_size request)]
    rfl
  · dsimp only
    unfold childAt
    rw [dite_eq_left found]
    obtain ⟨parent', j', sent', sameParent, sameOrdinal⟩ := found.choose_spec
    obtain rfl : j' = j := Fin.ext sameOrdinal
    exact unique sent' sent sameParent

end VLean.K.Slot.CtorPositions

/-! ## The requests of a history batch -/

namespace VLean.K.History.Batch
open Swirl J0 Expressions
open K.Nested (View.CtorPositions)
open Slot.CtorPositions (Owner table)

variable {key : OracleCircuit} {params : Array F} {log : Log}
  (b : History.Batch key params log) {kid parent j : F}

/-- The slot reads and the address openings of a constructor-owner request. -/
theorem ctor_owner (layout : Layout key)
    (owners : Slot.CtorPositions.checkInventory key = true)
    (sent : ((86, [kid, parent, j]), (1 : F)) ∈ b.events) :
    Owner log b.w.traces b.events kid parent j :=
  Slot.CtorPositions.owner_of_request b.evaluated owners layout.judgments.addresses b.logged sent

/-- The address of the former has code 4 and that of the constructor has code 5. -/
theorem ctor_owner_codes (layout : Layout key) (setup : Setup params log)
    (owners : Slot.CtorPositions.checkInventory key = true)
    (sent : ((86, [kid, parent, j]), (1 : F)) ∈ b.events) :
    codeAt log (Address.read b.w.traces parent) = 4 ∧
      codeAt log (Address.read b.w.traces kid) = 5 := by
  have owner := b.ctor_owner layout owners sent
  obtain ⟨_, former⟩ := owner.formerSlot
  obtain ⟨_, ctor⟩ := owner.ctorSlot
  exact ⟨b.code_of_slot layout setup former, b.code_of_slot layout setup ctor⟩

/-- The requests of the batch read their constructors from the table of the batch. -/
theorem table_positions (ids : Assignment) (layout : Layout key) (setup : Setup params log)
    (owners : Slot.CtorPositions.checkInventory key = true) :
    View.CtorPositions b.events (b.localReader ids) (table b.events (b.localReader ids).slot) := by
  apply Slot.CtorPositions.positions_of_unique
  intro kid parent j kid' parent' sent sent' same
  change ids.slot (Address.read b.w.traces parent) = ids.slot (Address.read b.w.traces parent') at same
  change ids.slot (Address.read b.w.traces kid) = ids.slot (Address.read b.w.traces kid')
  exact congrArg ids.slot ((b.ctor_owner layout owners sent).child_unique setup.good setup.functional
    (b.ctor_owner layout owners sent') (ids.distinct same))

/-- Each constructor request is read at its ordinal in one table of constructors. -/
theorem ctor_positions (ids : Assignment) (layout : Layout key) (setup : Setup params log)
    (owners : Slot.CtorPositions.checkInventory key = true) :
    ∃ ctors, View.CtorPositions b.events (b.localReader ids) ctors :=
  ⟨_, b.table_positions ids layout setup owners⟩

end VLean.K.History.Batch

#print axioms VLean.K.Slot.CtorPositions.Owner.child_unique
#print axioms VLean.K.Slot.CtorPositions.Owner.located
#print axioms VLean.K.Slot.CtorPositions.positions_of_unique
#print axioms VLean.K.History.Batch.ctor_owner
#print axioms VLean.K.History.Batch.ctor_owner_codes
#print axioms VLean.K.History.Batch.table_positions
#print axioms VLean.K.History.Batch.ctor_positions
