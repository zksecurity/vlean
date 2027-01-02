import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Records.Rows
import Proof.K.History.Installation

/-! The stored type of a member under a committed root.

The batch and the schedule read the same digest. In the batch, a reference
names a member of the block by its coordinates or is the address of another
slot. Under the bound root this gives one slot for each reference, and the
two readings agree at these slots. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl J0 K K.Expressions Core.Admission CoreSoundness
open K.History (Assignment Batch Layout)
open K.History.Reuse (Stored)
open K.History.Batch (PackageChecks)
open K.Slot.FamilyIds (Exposes)
open K.Slot.CtorPositions (absorb_functional)
open ConLeche (Name ConstantInfo)
open TermAdmission (universeNames inputValue)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {bound addr ref : J0.Digest}

/-- The member at some coordinates under the root, for a relative reference
with these coordinates. -/
private def LocalTo (log : Log) (bound ref addr : J0.Digest) : Prop :=
  ∃ role i j : F, Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] ref ∧
    Absorb log J0.zero [address![54, role, i, j], bound] addr

/-- The slot of a reference in the interface of a block with this root. -/
private noncomputable def slotUnder (log : Log) (ids : Assignment) (bound ref : J0.Digest) : Nat := by
  classical
  exact if h : ∃ addr, LocalTo log bound ref addr then ids.slot h.choose else ids.slot ref

private theorem slotUnder_local (good : ¬Bad log) (functional : Functional log)
    (h : LocalTo log bound ref addr) : slotUnder log ids bound ref = ids.slot addr := by
  have found : ∃ addr, LocalTo log bound ref addr := ⟨_, h⟩
  rw [slotUnder, dite_eq_left found]
  obtain ⟨_, _, _, hash, opened⟩ := h
  obtain ⟨_, _, _, hash', opened'⟩ := found.choose_spec
  obtain ⟨rfl, rfl, rfl⟩ := K.Family.RuleFields.local_reference_unique good hash hash'
  exact congrArg ids.slot (absorb_functional functional opened' opened)

private theorem slotUnder_refers (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key)
    {at_ : K.Slot.FamilyIds.Coords} {q id : F} {n : Nat}
    (own : K.Family.Relative.Bound b.w.traces b.events log q id at_ bound)
    (refers : K.Family.Relative.Refers ids.slot b.w.traces b.events log q ref n) :
    slotUnder log ids bound ref = n := by
  obtain ⟨_, replay⟩ := setup.replay
  have relative := checks.common.relative
  obtain ⟨slot, reference, rfl⟩ := refers
  rcases K.Family.Relative.reference_cases b.evaluated relative.rules relative.members relative.sealed
      layout.privacy replay b.logged reference
    with ⟨at', bound', other, hash⟩ | ⟨rfl, _, _, record⟩
  · obtain rfl := K.Family.Common.common_self b layout setup checks.common q ⟨_, _, own⟩ ⟨_, _, other⟩
    exact slotUnder_local setup.good setup.functional ⟨_, _, _, hash, other.address⟩
  · rw [slotUnder, dite_eq_right]
    rintro ⟨_, _, _, _, hash, _⟩
    exact K.Family.Relative.address_not_local b layout setup record hash

/-- A relative reading is a reading for any function that gives its slots. -/
private theorem reads_of_relative {slots : J0.Digest → Nat → Prop} {slot : J0.Digest → Nat}
    {d : J0.Digest} {e : VLean.Expr} (good : ¬Bad log) (h : K.Family.Relative.Reads log slots d e)
    (same : ∀ {ref n}, slots ref n → slot ref = n) : Reads log (K.Judgment.references log slot) d e := by
  induction h with
  | bvar h => exact .bvar good h
  | sort h => exact .sort good h
  | const h ref =>
    rw [← same ref]
    exact .const good h
  | app h _ _ f a => exact .app good h f a
  | lam h _ _ f a => exact .lam good h f a
  | pi h _ _ f a => exact .pi good h f a
  | letE h _ _ _ t v b => exact .letE good h t v b
  | proj h ref _ t =>
    rw [← same ref]
    exact .proj good h t
  | natLit h => exact .natLit good h
  | strLit h => exact .strLit good h

/-- The interface digest of the type of a stored member reads as this type. -/
private theorem stored_reads (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key)
    {role i j : F} {info header name type : J0.Digest} {rest : List J0.Digest} {u : Nat} {e : VLean.Expr}
    (own : Absorb log J0.zero [address![54, role, i, j], bound] addr)
    (exposed : Exposes log addr info) (opened : Absorb log J0.zero (header :: name :: type :: rest) info)
    (stored : Stored b ids (ids.slot addr) u e) :
    Reads log (K.Judgment.references log (slotUnder log ids bound)) type e := by
  obtain ⟨id, _, _, _, _, _, _, _, _, kind, declared, sent, slot, _, rfl⟩ := stored
  have address : Address.read b.w.traces id = addr := ids.distinct slot
  obtain ⟨_, _, _, _, at_, exposed', _, _, _, _, opens, asked⟩ :=
    K.Family.MemberType.type_of_slot b layout setup checks.common.relative checks.memberTypes sent kind declared
  rw [address] at exposed'
  obtain rfl := exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opens).symm.trans (blocks_of_absorb setup.good opened)
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, rfl, _⟩ := same
  have root := at_.address
  rw [address] at root
  have same := (blocks_of_absorb setup.good root).symm.trans (blocks_of_absorb setup.good own)
  simp only [List.cons.injEq, and_true, true_and] at same
  obtain ⟨_, rfl⟩ := same
  exact reads_of_relative setup.good (K.Family.Relative.term_reads b layout setup checks.terms ids asked)
    (slotUnder_refers b layout setup checks at_)

/-- The universe count of the record is in the header. -/
private theorem Fits.arity {header : J0.Digest} {pin : ConstantInfo} (fits : Fits header pin) :
    ∃ (tag u : F) (fields : List F), header = tag :: u :: fields ∧
      u.val = pin.toConstantVal.levelParams.length := by
  cases pin
  case indInfo =>
    obtain ⟨_, _, _, _, eq, arity⟩ := fits
    exact ⟨_, _, _, eq, arity⟩
  case ctorInfo =>
    obtain ⟨_, _, _, eq, arity, _⟩ := fits
    exact ⟨_, _, _, eq, arity⟩
  case recInfo =>
    obtain ⟨_, _, _, _, _, _, _, eq, arity, _⟩ := fits
    exact ⟨_, _, _, eq, arity⟩
  all_goals exact fits.elim

/-- A stored member at a committed address has the signature of its record,
under any names that agree with the members of the block. -/
theorem Commits.signature {members : List (F × Name)} {role : F} {pin : ConstantInfo}
    (commits : Commits log bound members role addr pin) (b : Batch key params log)
    (layout : Layout key) (setup : K.History.Setup params log) (checks : PackageChecks key)
    {u : Nat} {e : VLean.Expr} (stored : Stored b ids (ids.slot addr) u e) (names : Names)
    (named : ∀ m ∈ members, ∃ a, Absorb log J0.zero [address![54, m.1, 0, 0], bound] a ∧
      names.constant (ids.slot a) = m.2) :
    u = pin.toConstantVal.levelParams.length ∧
      inputValue names pin.toConstantVal.name u e = pin.toConstantVal.atLps (universeNames u) := by
  obtain ⟨info, header, name, type, rest, exposed, opened, fits, typed⟩ := commits.reading
  have count : u = pin.toConstantVal.levelParams.length := by
    obtain ⟨v, arity, rfl⟩ := stored.count layout setup checks.reuse
    rw [ids.address_slot] at arity
    obtain ⟨_, w, _, rfl, size⟩ := fits.arity
    rw [arity.eq setup.good ⟨_, _, exposed, _, _, _, opened⟩, size]
  subst count
  refine ⟨rfl, ?_⟩
  obtain ⟨x, reads, eq⟩ := typed (slotUnder log ids bound) names (by
    intro m mem d hash
    obtain ⟨a, opened, label⟩ := named m mem
    rw [slotUnder_local setup.good setup.functional ⟨_, _, _, hash, opened⟩, label])
  obtain rfl := reads.unique (stored_reads b layout setup checks commits.own exposed opened stored)
  exact congrArg (fun t => (⟨pin.toConstantVal.name, _, t⟩ : ConLeche.ConstantVal)) eq

end VLean.EndToEnd.Permissions
