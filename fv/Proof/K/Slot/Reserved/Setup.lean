import Proof.K.Slot.Reserved.Inventory
import Proof.K.NatOp.Setup

/-! The two roots for each reserved entry are consecutive in the exported
setup. The first is also in the list scanned by `setupResult` for repeated
first limbs. The setup, rather than a premise about a concrete permutation,
supplies the sign pairs and first-limb distinctness. -/

set_option autoImplicit false
namespace VLean.K.Slot.Reserved

open Swirl
open EndToEnd (Block Digest forward)
open private distinctFirstLimbs from Proof.K.Setup

def namePin (params : Array F) (i : Nat) : List F :=
  ExportCore.paramDigest params (nameSlot i)

def addressPin (params : Array F) (i : Nat) : List F :=
  ExportCore.paramDigest params (addressSlot i)

def nameNode (i : Nat) : Nat := SetupData.reservedNames.getD i 0
def addressNode (i : Nat) : Nat := SetupData.roots.getD (addressRoot i) 0

set_option maxRecDepth 20000 in
theorem name_root : ∀ i < pinCount, SetupData.roots[nameRoot i]? = some (nameNode i) := by
  decide

set_option maxRecDepth 20000 in
theorem address_root : ∀ i < pinCount, SetupData.roots[addressRoot i]? = some (addressNode i) := by
  decide

theorem scanned_name : ∀ i < pinCount, SetupData.reservedNames[i]? = some (nameNode i) := by
  decide

structure Pins (params : Array F) : Prop where
  nameNegative : ∀ i < pinCount, ∀ l < 8,
    cell params (nameSlot i + 1 + 2 * l) = -cell params (nameSlot i + 2 * l)
  addressNegative : ∀ i < pinCount, ∀ l < 8,
    cell params (addressSlot i + 1 + 2 * l) = -cell params (addressSlot i + 2 * l)
  distinct : ∀ i < pinCount, ∀ j < pinCount,
    cell params (nameSlot i) = cell params (nameSlot j) → i = j

private theorem slotValues {params : Array F} {root : Nat} {d : Digest}
    (slots : SignedSlots params root d) (l : Nat) (lt : l < 8) :
    cell params (16 * root + 2 * l) = d[l] ∧
    cell params (16 * root + 1 + 2 * l) = -d[l] := by
  obtain ⟨pos, neg⟩ := slots ⟨l, lt⟩
  rw [show 16 * root + 1 + 2 * l = 16 * root + 2 * l + 1 by omega]
  exact ⟨congrArg (fun x : Option F => x.getD 0) pos, congrArg (fun x : Option F => x.getD 0) neg⟩

attribute [local irreducible] SetupData.roots SetupData.steps SetupData.literals setupParams

theorem Pins.of_setupResult {arena : Array Digest} {params : Array F}
    (done : setupResult arena = some params) : Pins params := by
  unfold setupResult at done
  split at done
  · next checks =>
    have scanned := (Bool.and_eq_true_iff.mp checks).1
    rw [NatOp.distinctFirstLimbs_eq] at scanned
    have distinct := (NatOp.scan_distinct scanned).2
    generalize rootsEq : (SetupData.roots.mapM fun index => arena[index]?) = result at done
    cases result with
    | none => cases done
    | some digests =>
      have paramsEq := Option.some.inj done
      subst params
      have rootSlots (root node : Nat) (atRoot : SetupData.roots[root]? = some node) :
          ∃ d : Digest, arena[node]? = some d ∧ SignedSlots (Generated.signedParams digests) root d := by
        obtain ⟨d, atDigest, atNode⟩ := setup_mapM_lookup rootsEq atRoot
        exact ⟨d, atNode, signedParams_slots_of_lookup atDigest⟩
      constructor
      · intro i hi l hl
        obtain ⟨_, _, slots⟩ := rootSlots _ _ (name_root i hi)
        exact (slotValues slots l hl).2.trans (congrArg Neg.neg (slotValues slots l hl).1).symm
      · intro i hi l hl
        obtain ⟨_, _, slots⟩ := rootSlots _ _ (address_root i hi)
        exact (slotValues slots l hl).2.trans (congrArg Neg.neg (slotValues slots l hl).1).symm
      · intro i hi j hj same
        obtain ⟨a, atA, slotsA⟩ := rootSlots _ _ (name_root i hi)
        obtain ⟨b, atB, slotsB⟩ := rootSlots _ _ (name_root j hj)
        have firstA : cell (Generated.signedParams digests) (nameSlot i) = a[0] :=
          (slotValues slotsA 0 (by decide)).1
        have firstB : cell (Generated.signedParams digests) (nameSlot j) = b[0] :=
          (slotValues slotsB 0 (by decide)).1
        exact distinct i j _ _ a b (by simpa using scanned_name i hi)
          (by simpa using scanned_name j hj) atA atB (firstA.symm.trans (same.trans firstB))
  · cases done

/-- A successful run of the shared setup program supplies all pin facts
used by the reserved-name branch. -/
theorem pins_of_mem_support {p : Equiv.Perm Block} {params : Array F}
    {start finish : Finset Block}
    (setup : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start)) :
    Pins params := by
  obtain ⟨arena, done⟩ := NatOp.setupResult_of_mem_support setup
  exact Pins.of_setupResult done

/-- In a logged replay, each pin is the complete digest of its setup node. -/
theorem pinDigests_of_replay {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : ExportCore.SetupReplay arena params log) {i : Nat} (hi : i < pinCount) :
    namePin params i = (arena (nameNode i)).toList ∧
    addressPin params i = (arena (addressNode i)).toList :=
  ⟨ExportCore.root_digest replay (name_root i hi),
    ExportCore.root_digest replay (address_root i hi)⟩

section
attribute [local semireducible] SetupData.steps SetupData.literals SetupData.roots
set_option maxRecDepth 20000

private theorem literalCount : SetupData.literals.size = 460 := by rfl

private theorem stepCount : SetupData.steps.size = 9267 := by
  rw [SetupData.steps, ← Array.length_toList, Array.toList_flatten]
  rfl

set_option maxRecDepth 20000 in
private theorem nodeBounds : ∀ i < pinCount,
    (460 ≤ nameNode i ∧ nameNode i < 9727) ∧ (460 ≤ addressNode i ∧ addressNode i < 9727) := by
  decide
end

/-- Both roots are outputs of actual setup invocations. Subtracting the
literal count from a node index gives its step index in the replay. -/
theorem pinCalls_of_replay {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : ExportCore.SetupReplay arena params log) {i : Nat} (hi : i < pinCount) :
    (∃ l r, SetupData.steps[nameNode i - SetupData.literals.size]? = some (l, r) ∧
      (⟨(arena l).toList, (arena r).toList, namePin params i⟩ : J0.Call) ∈ log) ∧
    (∃ l r, SetupData.steps[addressNode i - SetupData.literals.size]? = some (l, r) ∧
      (⟨(arena l).toList, (arena r).toList, addressPin params i⟩ : J0.Call) ∈ log) := by
  have invocation (node : Nat) (lo : 460 ≤ node) (hi : node < 9727) :
      ∃ l r, SetupData.steps[node - SetupData.literals.size]? = some (l, r) ∧
        (⟨(arena l).toList, (arena r).toList, (arena node).toList⟩ : J0.Call) ∈ log := by
    let j := node - SetupData.literals.size
    have bound : j < SetupData.steps.size := by
      dsimp only [j]
      rw [literalCount, stepCount]
      omega
    have got : SetupData.steps[j]? = some (SetupData.steps[j]) := Array.getElem?_eq_getElem bound
    obtain ⟨⟨l, r⟩, step⟩ : ∃ lr, SetupData.steps[j]? = some lr := ⟨_, got⟩
    have call := replay.step j l r step
    have atNode : SetupData.literals.size + j = node := by
      dsimp only [j]
      rw [literalCount]
      omega
    rw [atNode] at call
    exact ⟨l, r, step, call⟩
  rw [(pinDigests_of_replay replay hi).1, (pinDigests_of_replay replay hi).2]
  obtain ⟨⟨nameLo, nameHi⟩, ⟨addressLo, addressHi⟩⟩ := nodeBounds i hi
  exact ⟨invocation _ nameLo nameHi, invocation _ addressLo addressHi⟩

end VLean.K.Slot.Reserved
