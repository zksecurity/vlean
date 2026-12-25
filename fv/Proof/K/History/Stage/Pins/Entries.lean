import Proof.K.History.Stage.Context
import Proof.K.History.PublishedPins
import Proof.EndToEnd.Readback.Assignment
import Proof.EndToEnd.Readback.Recursors.Pins

/-! The reserved names at the entries of a block that has not been
installed. The addresses of the entries already determine their roles.
In particular a pinned address is not a recursor, so no rule about the
names of recursors is needed. -/

set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Admission Core.Families TermAdmission
open EndToEnd.Pins (Named Index label)
open PublishedPins (SlotPins pointNames quotientNames protectedName)
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode)
open private familyRecord_allowed generatedFamily_allowed allowedIdentity outsideFamily
  from Proof.K.History.PublishedPins.Names
open private roles_at_entry from Proof.K.History.PublishedPins.Environment
open private familyRecord_binaryFree generatedFamily_binaryFree binaryFree binaryName_at
  pinName_protected entryClass from Proof.K.History.PrimitiveNames.Environment

variable {ids : Assignment} {params : Array F} {log : J0.Log}
  {B : Core.Families.Block} {h : Reserved.History} {e : Core.Families.Entry}

/-- The setup log opens every pinned address with a role other than that
of a recursor. The entry at a protected name has such an address. -/
theorem recursor_unprotected (setup : Setup params log) (named : Named params ids)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (mem : e ∈ B.entries) {j : Nat} (pos : e.position = .recursor j) :
    e.constant.name ∉ Reserved.protectedNames := by
  intro reserved
  obtain ⟨address, index, tail, payload, opened⟩ := bound e mem
  have same : ids.name (ids.slot address) = e.constant.name :=
    (congrArg ids.name index).symm.trans (labels e mem)
  obtain ⟨i, rfl⟩ := named.protected.mp (same ▸ reserved)
  obtain ⟨_, replay⟩ := setup.replay
  apply EndToEnd.Pins.address_prefix replay setup.good i
  rw [Expressions.blocks_of_absorb setup.good opened, Point.familyRole, pos]
  rfl

/-- A matched block publishes no name of a point or quotient role. -/
theorem entry_excluded (setup : Setup params log) (named : Named params ids)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (matched : Reserved.blockMatches h B = true) (mem : e ∈ B.entries) :
    e.constant.name ∉ pointNames ++ quotientNames ∧ e.constant.name ∉ binaryNames := by
  have recursor := @recursor_unprotected ids params log B e setup named bound labels mem
  obtain ⟨m, id, only, identity, former, size, ctor⟩ := blockMatches_decode matched
  have allowed := identity.elim familyRecord_allowed generatedFamily_allowed
  have binary := identity.elim familyRecord_binaryFree generatedFamily_binaryFree
  simp only [allowedIdentity, outsideFamily, binaryFree, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at allowed binary
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap] at mem
  rcases mem with
    (⟨⟨m', j⟩, hm, rfl⟩ | ⟨⟨m', j⟩, hm, ⟨⟨c, k⟩, hc, rfl⟩⟩) | ⟨⟨m', j⟩, hm, rfl⟩
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    simpa only [former] using And.intro allowed.1 binary.1
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    have get := List.mk_mem_zipIdx_iff_getElem?.mp hc
    have lt : k < id.constructors.length := size.symm ▸ (List.getElem?_eq_some_iff.mp get).1
    have eq := ctor k c _ get (List.getElem?_eq_getElem lt)
    exact eq ▸ ⟨allowed.2 _ (List.getElem_mem lt), binary.2 _ (List.getElem_mem lt)⟩
  · have free := recursor rfl
    refine ⟨fun bad => free (protectedName ?_), fun bad => free (List.mem_append_left _ bad)⟩
    rw [List.append_assoc]
    exact List.mem_append_right _ bad

variable {Γ : Context} {es : List Core.Families.Entry} {i : Nat}

/-- The fixed observations at an entry agree with its reserved name. -/
theorem entry_pins (setup : Setup params log) (named : Named params ids)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (found : B.entries.find? (fun v => v.constant.index == i) = some e) :
    SlotPins (withTypes Γ B (Reserved.roles h) es).1 i e.constant.name := by
  have mem := List.mem_of_find?_eq_some found
  constructor
  all_goals
    intro eq
    have reserved : e.constant.name ∈ Reserved.protectedNames := eq ▸ (by decide)
    have matched := auth e mem reserved
    first
      | exact ((entry_excluded setup named bound labels matched mem).1 (eq ▸ (by decide))).elim
      | have roles := roles_at_entry mem matched reserved
        simp only [withTypes, found, Option.map_some, Option.getD_some]
        rw [roles, eq]
        rfl

/-- The class assigned by the role of an entry is the class of its address. -/
theorem entry_class (setup : Setup params log) (named : Named params ids)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true) (mem : e ∈ B.entries) :
    ((Reserved.roles h B e.position).map (·.natOpClass)).getD 0 =
      NatOp.classOf params (ids.address e.constant.index) := by
  rw [entryClass mem]
  obtain ⟨address, index, _⟩ := bound e mem
  have name : ids.name (ids.slot address) = e.constant.name :=
    (congrArg ids.name index).symm.trans (labels e mem)
  rw [show ids.address e.constant.index = address from
    (congrArg ids.address index).trans (ids.address_slot address)]
  by_cases pin : ∃ n < 15, NatOp.pinDigest params n = address
  · obtain ⟨n, lt, eq⟩ := pin
    rw [NatOp.classOf_pin setup.pins lt eq]
    have role : e.constant.name = _ := name.symm.trans (eq ▸ named.primitive n lt)
    have matched := auth e mem (role ▸ pinName_protected lt)
    by_cases succ : n = 14
    · subst n
      exact ite_eq_left ⟨matched, role⟩
    · rw [ite_eq_right succ] at role
      exact ((entry_excluded setup named bound labels matched mem).2
        (role ▸ List.mem_of_getElem? (binaryName_at (by omega : n < 14)))).elim
  · rw [NatOp.classOf_eq_zero fun n lt eq => pin ⟨n, lt, eq⟩, ite_eq_right]
    rintro ⟨_, succ⟩
    exact pin ⟨14, by decide, ids.distinct (ids.labels
      ((named.primitive 14 (by decide)).trans (name.trans succ).symm))⟩

end VLean.K.History.Stage
