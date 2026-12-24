import Proof.EndToEnd.Recursion
import Proof.Swirl.Tables

/-! Recover the public vectors of a link or join child from the checked frame. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl hiding Child
open J0.Encoding (unpackRoots)

namespace JoinFrame

private theorem matchingArities {shapes : List AirShape}
    {values : List (Array F)} (len : shapes.length = values.length)
    (required : ∀ s ∈ shapes, s.arity = 0 ∨ s.required = true)
    (matched : ((shapes.zip values).all fun (s, v) =>
      v.size == s.arity || (!s.required && v.isEmpty)) = true) :
    values.map Array.size = shapes.map AirShape.arity := by
  induction shapes generalizing values with
  | nil => cases values <;> simp_all
  | cons s shapes ih =>
    cases values with
    | nil => simp at len
    | cons v values =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at matched
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih len (fun t ht => required t (List.mem_cons_of_mem _ ht)) matched.2⟩
      have head := matched.1
      rw [Bool.or_eq_true] at head
      rcases head with h | h
      · exact beq_iff_eq.mp h
      · rw [Bool.and_eq_true] at h
        obtain ⟨absent, empty⟩ := h
        rcases required s List.mem_cons_self with hs | hs
        · rw [hs]
          exact Array.isEmpty_iff_size_eq_zero.mp empty
        · simp [hs] at absent

private theorem zipMatches {maxLog : Nat} {shapes : List AirShape} {heights : List (Option Nat)}
    {values : List (Array F)} (len : shapes.length = heights.length)
    (entries : ((shapes.zip (heights.zip values)).all fun (s, h, v) =>
      match h with
      | none => !s.required && v.isEmpty
      | some k => decide (k ≤ maxLog) && v.size == s.arity) = true) :
    ((shapes.zip values).all fun (s, v) =>
      v.size == s.arity || (!s.required && v.isEmpty)) = true := by
  induction shapes generalizing heights values with
  | nil => rfl
  | cons s shapes ih =>
    cases heights with
    | nil => simp at len
    | cons h heights =>
      cases values with
      | nil => rfl
      | cons v values =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at entries ⊢
        exact ⟨by cases h <;> simp_all, ih (by simpa using len) entries.2⟩

private theorem checkShape_matches {c : Circuit} {values : List (Array F)}
    {heights : List (Option Nat)} (h : checkShape c values heights = true) :
    c.matchesPublicValues values = true := by
  simp only [checkShape, Bool.and_eq_true, beq_iff_eq] at h
  have len := h.1.1.1.1.2
  simp only [Circuit.matchesPublicValues, Bool.and_eq_true, beq_iff_eq]
  refine ⟨len.trans h.1.1.1.2, zipMatches (maxLog := c.maxLog) len ?_⟩
  apply List.all_eq_true.mpr
  intro entry he
  have hh := List.all_eq_true.mp h.1.2 entry he
  obtain ⟨s, h, v⟩ := entry
  cases h <;> simp_all

theorem treeMatches {kernel : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {t : Tree} {out : Export} {k : Kind}
    (checked : TreeChecked p seen (recursiveKeys kernel) pub t out)
    (source : out.source = .checked k) :
    ((recursiveKeys kernel).get k).circuit.matchesPublicValues out.publicValues = true := by
  cases checked with
  | other => cases source
  | kernel _ rows =>
    cases source
    exact checkShape_matches (evaluate_guard rows.sat.choose_spec.1).1
  | unary _ parent | binary _ _ _ parent =>
    cases source
    obtain ⟨c, hc, rc⟩ := parent.recursive
    obtain ⟨_, _, rows⟩ := rc.rows
    have hm := checkShape_matches (evaluate_guard rows.sat.choose_spec.1).1
    simpa only [Circuits.get, hc] using hm

/-- The modeled link and joins export 47 and 45 public vectors respectively.
Only the key and statement AIRs have nonzero arity. -/
theorem exportedArities {kernel : OracleCircuit} {k : Kind} (hk : k ≠ .K)
    {values : List (Array F)}
    (h : ((recursiveKeys kernel).get k).circuit.matchesPublicValues values = true) :
    values.map Array.size = 66 :: 16 :: List.replicate (if k = .L then 45 else 43) 0 := by
  simp only [Circuit.matchesPublicValues, Bool.and_eq_true, beq_iff_eq] at h
  rw [matchingArities h.1 _ h.2]
  · cases k
    · exact (hk rfl).elim
    · rfl
    · rfl
    · rfl
  · cases k
    · exact (hk rfl).elim
    · change ∀ s ∈ L.Generated.shapes, s.arity = 0 ∨ s.required = true
      decide +kernel
    · change ∀ s ∈ J0.Generated.shapes, s.arity = 0 ∨ s.required = true
      decide +kernel
    · change ∀ s ∈ J0.Generated.shapes, s.arity = 0 ∨ s.required = true
      decide +kernel

theorem childArities {kernel : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {t : Tree} {out : Export} {d : J.Depth} {cache : Digest}
    (checked : TreeChecked p seen (recursiveKeys kernel) pub t out)
    (compat : ChildCompatible (recursiveKeys kernel) pub.setup d.key cache out) :
    out.publicValues.map Array.size =
      66 :: 16 :: List.replicate (if d = .zero then 45 else 43) 0 := by
  cases hs : out.source with
  | checked k =>
    rw [ChildCompatible, hs] at compat
    have hk := compat.1
    have hm := treeMatches checked hs
    cases d <;> cases k <;> simp [J.Depth.key, childKeys] at hk <;>
      exact exportedArities (by decide) hm
  | other h =>
    obtain ⟨⟨k, hk, hm⟩, _⟩ : (∃ k ∈ childKeys d.key,
        ((recursiveKeys kernel).get k).circuit.matchesPublicValues out.publicValues = true) ∧ _ := by
      simpa only [ChildCompatible, hs] using compat
    cases d <;> cases k <;> simp [J.Depth.key, childKeys] at hk <;>
      exact exportedArities (by decide) hm

private theorem emptyTail {values : List (Array F)} {n : Nat}
    (h : values.map Array.size = List.replicate n 0) : values = List.replicate n #[] := by
  induction values generalizing n with
  | nil => cases n <;> simp_all
  | cons a rest ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h ⊢
      exact ⟨Array.eq_empty_of_size_eq_zero h.1, ih h.2⟩

theorem unpackValues (r : Roots) : (unpackRoots r).values.toArray = r.values := by
  apply Array.toList_inj.mp
  simp [unpackRoots, J0.Roots.values, Roots.values, J0.Encoding.unpack, Vector.toList]

theorem publicVectors {values : List (Array F)} {n : Nat}
    (h : values.map Array.size = 66 :: 16 :: List.replicate n 0) :
    ∃ (keys : Array F) (r : Roots), keys.size = 66 ∧
      values = keys :: r.values :: List.replicate n #[] := by
  cases values with
  | nil => simp at h
  | cons keys rest =>
    cases rest with
    | nil => simp at h
    | cons roots tail =>
      simp only [List.map_cons, List.cons.injEq] at h
      have len : roots.toList.length = 16 := by simpa using h.2.1
      let r : Roots :=
        ⟨J0.Encoding.pack (roots.toList.take 8) (by simp [len]),
         J0.Encoding.pack (roots.toList.drop 8) (by simp [len])⟩
      refine ⟨keys, r, h.1, ?_⟩
      have hr : r.values = roots := by
        rw [← unpackValues]
        simp [r, unpackRoots, J0.Roots.values, List.take_append_drop]
      rw [hr, emptyTail h.2.2]

end JoinFrame
end VLean.EndToEnd
