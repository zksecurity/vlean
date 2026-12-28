import Spec.Rules.Environment

/-! Byte length of the canonical little-endian 24-bit representation. -/

set_option autoImplicit false
namespace VLean.K.Literals.Bounded
open Core.Arithmetic

def byteCount (count top : Nat) : Nat :=
  3 * (count - 1) + 1 + (if 255 < top then 1 else 0) + (if 65535 < top then 1 else 0)

private theorem log2_cons {n low : Nat} (nz : n ≠ 0) (lo : low < base) :
    (low + base * n).log2 = 24 + n.log2 := by
  have pos : 0 < n := Nat.pos_of_ne_zero nz
  have lower := Nat.log2_self_le nz
  have upper : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  apply (Nat.log2_eq_iff (by change low + 16777216 * n ≠ 0; omega)).2
  rw [Nat.add_assoc 24, Nat.pow_add, Nat.pow_add]
  change 16777216 * 2 ^ n.log2 ≤ low + 16777216 * n ∧
    low + 16777216 * n < 16777216 * 2 ^ (n.log2 + 1)
  change low < 16777216 at lo
  omega

private theorem log2_snoc (prior : Digits) {top : Fin base} (nonzero : top.val ≠ 0) :
    decode (prior ++ [top]) ≠ 0 ∧
      (decode (prior ++ [top])).log2 = 24 * prior.length + top.val.log2 := by
  induction prior with
  | nil => simpa [decode] using nonzero
  | cons x xs ih =>
    obtain ⟨nz, eq⟩ := ih
    simp only [List.cons_append, decode, List.length_cons]
    refine ⟨?_, ?_⟩
    · have pos := Nat.pos_of_ne_zero nz
      change x.val + 16777216 * decode (xs ++ [top]) ≠ 0
      omega
    · rw [log2_cons nz x.isLt, eq]
      omega

private theorem top_bytes (top : Fin base) (nonzero : top.val ≠ 0) :
    top.val.log2 / 8 =
      (if 255 < top.val then 1 else 0) + (if 65535 < top.val then 1 else 0) := by
  have h8 := Nat.log2_lt (n := top.val) (k := 8) nonzero
  have h16 := Nat.log2_lt (n := top.val) (k := 16) nonzero
  have h24 := (Nat.log2_lt nonzero).2 (show top.val < 2 ^ 24 from top.isLt)
  split <;> split <;> omega

/-- The AIR formula based on the last limb gives exactly the byte count in
literalWordCount, including the one-byte encoding of zero. -/
theorem decode_byteCount (literal : Core.Primitive.Literal) :
    (decode literal.digits).log2 / 8 + 1 =
      byteCount literal.digits.length (digit literal.digits (literal.digits.length - 1)) := by
  obtain ⟨xs, canonical⟩ := literal
  change (decode xs).log2 / 8 + 1 = byteCount xs.length (digit xs (xs.length - 1))
  cases last : xs.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp last]
    decide
  | some top =>
    have nz : top.val ≠ 0 := by
      intro z
      have zero : top = 0 := Fin.ext z
      exact canonical (last.trans (congrArg some zero))
    have topAt : digit xs (xs.length - 1) = top.val := by
      rw [digit, ← List.getLast?_eq_getElem?, last]
      rfl
    obtain ⟨prior, rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [topAt, (log2_snoc prior nz).2]
    simp only [byteCount, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    have bytes := top_bytes top nz
    by_cases mid : 255 < top.val <;> by_cases high : 65535 < top.val <;>
      simp only [mid, high, ite_true, ite_false] at bytes ⊢ <;> omega

end VLean.K.Literals.Bounded
