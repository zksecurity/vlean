import Proof.K.Slot.Reserved.Setup

/-! A matching first limb selects one candidate. A matching full name keeps
all eight comparison gates open, so the address and public-flag
constraints are active. -/

set_option autoImplicit false
namespace VLean.K.Slot.Reserved

open Swirl

structure Valid (params : Array F) (r : Frame) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ poly ∈ zeros, total params r poly = 0

variable {params : Array F} {r : Frame}

private theorem firstTest_mem {i : Nat} (hi : i < pinCount) {e : Swirl.Expr}
    (mem : e ∈ Shape.isZero 0 (firstLimb i) (pick i) (pick i + 1)) : e ∈ zeros := by
  have listed : e ∈ (List.range pinCount).flatMap
      (fun j => Shape.isZero 0 (firstLimb j) (pick j) (pick j + 1)) :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, mem⟩
  simp only [zeros, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl listed)))

private theorem nameTest_mem {l : Nat} (hl : l < 8) {e : Swirl.Expr}
    (mem : e ∈ nameTest l) : e ∈ zeros := by
  have listed := List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, mem⟩
  simp only [zeros, List.mem_append]
  exact Or.inl (Or.inl (Or.inr listed))

private theorem Valid.pickBit (h : Valid params r) (pins : Pins params)
    {i : Nat} (hi : i < pinCount) :
    cell r.cur (pick i) = if cell r.cur 14 = cell params (nameSlot i) then 1 else 0 := by
  have value : total params r (firstLimb i) = cell r.cur 14 - cell params (nameSlot i) := by
    have neg : cell params (nameSlot i + 1) = -cell params (nameSlot i) :=
      pins.nameNegative i hi 0 (by decide)
    simp only [firstLimb, total, neg]
    grind
  rcases NatOp.indicator (fun e he => h.zero e (firstTest_mem hi he)) h.live with
    ⟨zero, on⟩ | ⟨nonzero, off⟩
  · rw [value] at zero
    have same : cell r.cur 14 = cell params (nameSlot i) := by grind
    simp [same, on]
  · have other : cell r.cur 14 ≠ cell params (nameSlot i) := fun eq => nonzero (by
      rw [value, eq]
      grind)
    simp [other, off]

private theorem digest_limbs {a : Array F} {start slot : Nat} :
    L.cols a start 8 = ExportCore.paramDigest params slot ↔
      ∀ l < 8, cell a (start + l) = cell params (slot + 2 * l) := by
  constructor
  · intro eq l lt
    have atLimb := congrArg (fun digest : List F => digest[l]?) eq
    simpa [ExportCore.paramDigest, L.cols, List.getElem?_map,
      List.getElem?_range lt, List.getElem?_range' lt] using atLimb
  · intro limbs
    apply List.ext_getElem (by simp [L.cols, ExportCore.paramDigest])
    intro l hl _
    have lt : l < 8 := by simpa [L.cols] using hl
    simp [L.cols, ExportCore.paramDigest, limbs l lt]

private theorem total_picks :
    total params r picks = ((List.range pinCount).map fun i => cell r.cur (pick i)).sum := by
  rw [picks, NatOp.total_sum, List.map_map,
    ← show pinCount - 1 + 1 = pinCount by decide,
    ← NatOp.sum_shift (fun i => cell r.cur (pick i))]
  rfl

private theorem total_address (l : Nat) :
    total params r (candidateAddress l) =
      ((List.range pinCount).map fun i =>
        cell r.cur (pick i) * cell params (addressSlot i + 2 * l)).sum := by
  rw [candidateAddress, NatOp.total_sum, List.map_map,
    ← show pinCount - 1 + 1 = pinCount by decide,
    ← NatOp.sum_shift (fun i => cell r.cur (pick i) * cell params (addressSlot i + 2 * l))]
  rfl

private theorem Valid.reservedGate (h : Valid params r) (pins : Pins params)
    {i : Nat} (hi : i < pinCount) (nameEq : L.cols r.cur 14 8 = namePin params i) :
    cell r.cur (gate 8) = 1 ∧ cell r.cur (pick i) = 1 ∧
      ∀ j < pinCount, j ≠ i → cell r.cur (pick j) = 0 := by
  have limbs := digest_limbs.mp nameEq
  have first : cell r.cur 14 = cell params (nameSlot i) := limbs 0 (by decide)
  have on : cell r.cur (pick i) = 1 := by rw [h.pickBit pins hi, ite_eq_left first]
  have off : ∀ j < pinCount, j ≠ i → cell r.cur (pick j) = 0 := by
    intro j hj other
    rw [h.pickBit pins hj, ite_eq_right]
    exact fun eq => other (pins.distinct j hj i hi (eq.symm.trans first))
  have found : total params r picks = 1 := by
    rw [total_picks, NatOp.range_one hi off, on]
  have start : cell r.cur (gate 0) = 1 := by
    have poly := h.zero candidateGate (by simp [zeros])
    simp only [candidateGate, total, h.live, found, Fin.one_mul] at poly
    grind
  have gap (l : Nat) (hl : l < 8) : total params r (nameGap l) = 0 := by
    rw [nameGap, NatOp.total_sum, List.map_map]
    change cell r.cur (14 + l) + ((List.range pinCount).map fun j =>
      cell r.cur (pick j) * cell params (nameSlot j + 1 + 2 * l)).sum = 0
    rw [NatOp.range_one hi (fun j hj other => by rw [off j hj other]; grind),
      on, pins.nameNegative i hi l hl, limbs l hl]
    grind
  have allOn (l : Nat) (hl : l ≤ 8) : cell r.cur (gate l) = 1 := by
    induction l with
    | zero => exact start
    | succ l ih =>
      have lt : l < 8 := by omega
      have active := ih (by omega)
      have tested := NatOp.indicator (gate := gate l) (value := nameGap l)
        (bit := gate l + 1) (inverse := gate l + 2)
        (fun e he => h.zero e (nameTest_mem lt (List.mem_append_left _ he))) active
      have bit := (tested.resolve_right fun other => other.1 (gap l lt)).2
      have advanceZero := h.zero (advance l) (nameTest_mem lt (by simp [nameTest]))
      simp only [advance, total, active, bit, Fin.one_mul] at advanceZero
      grind
  exact ⟨allOn 8 (by decide), on, off⟩

/-- All eight address limbs of a live row with a reserved name are pinned.
The same selector enforces the public flag. -/
theorem Valid.address_and_public (h : Valid params r) (pins : Pins params)
    {i : Nat} (hi : i < pinCount) (nameEq : L.cols r.cur 14 8 = namePin params i) :
    L.cols r.cur 22 8 = addressPin params i ∧ cell r.cur 38 = 0 := by
  obtain ⟨gateOn, on, off⟩ := h.reservedGate pins hi nameEq
  constructor
  · apply digest_limbs.mpr
    intro l hl
    have candidate : total params r (candidateAddress l) = cell params (addressSlot i + 2 * l) := by
      rw [total_address, NatOp.range_one hi (fun j hj other => by rw [off j hj other]; grind), on]
      exact Fin.one_mul _
    have mem : addressEq l ∈ zeros := by
      have listed : addressEq l ∈ (List.range 8).map addressEq :=
        List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩
      simp only [zeros, List.mem_append]
      exact Or.inl (Or.inr listed)
    have equal := h.zero (addressEq l) mem
    simp only [addressEq, total, gateOn, candidate, Fin.one_mul] at equal
    grind
  · simpa only [publicEq, total, gateOn, Fin.one_mul] using h.zero publicEq (by simp [zeros])

end VLean.K.Slot.Reserved
