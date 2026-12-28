import Proof.K.Nested.LiteralHash.Padding
import Proof.K.Judgment.Arithmetic.Canonical
import Proof.J0.Functional
import ConLeche.Kernel.Expr

/-! The shared log is functional on a literal's complete block stream.
The decoder's canonical natural digits and Unicode scalars determine that
stream, including its count and zero padding. -/

set_option autoImplicit false
namespace VLean.K.Nested.LiteralHash
open Swirl J0 Literals

private theorem absorb_unique {log : Log} (functional : Functional log)
    {state a b : Digest} {blocks : List Digest}
    (left : Absorb log state blocks a) (right : Absorb log state blocks b) : a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | step one _ ih =>
    cases right with
    | step two tail =>
      cases functional _ one _ two rfl rfl
      exact ih tail

private theorem flatten_length {bs : List Digest}
    (width : ∀ block ∈ bs, List.length block = 8) :
    bs.flatten.length = 8 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp [width b (by simp), ih (fun block mem => width block (by simp [mem])), Nat.mul_add, Nat.add_comm]

private theorem blocks_eq_of_flatten_eq {as bs : List Digest}
    (widthA : ∀ block ∈ as, List.length block = 8)
    (widthB : ∀ block ∈ bs, List.length block = 8)
    (eq : as.flatten = bs.flatten) : as = bs := by
  induction as generalizing bs with
  | nil =>
    have len := congrArg List.length eq
    rw [flatten_length widthB] at len
    exact (List.length_eq_zero_iff.mp (by simpa using len)).symm
  | cons a as ih =>
    cases bs with
    | nil =>
      have len := congrArg List.length eq
      rw [flatten_length widthA] at len
      simp at len
    | cons b bs =>
      have len := (widthA a (by simp)).trans (widthB b (by simp)).symm
      obtain ⟨rfl, rest⟩ := List.append_inj eq len
      rw [ih (fun d hd => widthA d (by simp [hd])) (fun d hd => widthB d (by simp [hd])) rest]

theorem PackedOpening.unique {log : Log} (functional : Functional log)
    {tag count : F} {a b xs : Digest}
    (left : PackedOpening log tag count a xs) (right : PackedOpening log tag count b xs) : a = b := by
  obtain ⟨inlineA, restA, openA, widthA, widthsA, enoughA, tightA, payloadA, padA⟩ := left.blocks
  obtain ⟨inlineB, restB, openB, widthB, widthsB, enoughB, tightB, payloadB, padB⟩ := right.blocks
  rw [flatten_length widthsA] at enoughA
  rw [flatten_length widthsB] at enoughB
  have chunks : restA.length = restB.length := by
    rcases Nat.lt_trichotomy restA.length restB.length with lt | eq | gt
    · have h := tightB (by intro eq; simp [eq] at lt)
      rw [flatten_length widthsB] at h
      omega
    · exact eq
    · have h := tightA (by intro eq; simp [eq] at gt)
      rw [flatten_length widthsA] at h
      omega
  have full : inlineA ++ restA.flatten = inlineB ++ restB.flatten := by
    apply List.ext_getElem (by simp [widthA, widthB, flatten_length widthsA, flatten_length widthsB, chunks])
    intro i hi hj
    by_cases used : i < count.val
    · have takeA : i < ((inlineA ++ restA.flatten).take count.val).length := by
        rw [List.length_take]
        exact Nat.lt_min.mpr ⟨used, hi⟩
      have takeB : i < ((inlineB ++ restB.flatten).take count.val).length := by
        rw [List.length_take]
        exact Nat.lt_min.mpr ⟨used, hj⟩
      have eq := congrArg (fun ds : List F => ds[i]?) (payloadA.symm.trans payloadB)
      simpa only [List.getElem?_eq_getElem takeA, List.getElem?_eq_getElem takeB,
        List.getElem_take, Option.some.injEq] using eq
    · rw [padA i hi (by omega), padB i hj (by omega)]
  obtain ⟨rfl, rest⟩ := List.append_inj full (widthA.trans widthB.symm)
  rw [blocks_eq_of_flatten_eq widthsA widthsB rest] at openA
  exact absorb_unique functional openA openB

private theorem nat_payload_eq {log : Log} {countA countB : F} {a b xs ys : Digest}
    (left : Terminal log 9 countA a xs) (right : Terminal log 9 countB b ys)
    (eq : Core.Arithmetic.decode (natDigits xs) = Core.Arithmetic.decode (natDigits ys)) : xs = ys := by
  have digits := Judgment.Arithmetic.digits_eq_of_decode left.canonical right.canonical eq
  have len : xs.length = ys.length := by simpa only [natDigits, List.length_map] using congrArg List.length digits
  apply List.ext_getElem len
  intro i hi hj
  have pos := congrArg (fun ds : Core.Arithmetic.Digits => ds[i]?) digits
  simp only [natDigits, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at pos
  have value : xs[i].val % Core.Arithmetic.base = ys[i].val % Core.Arithmetic.base := congrArg Fin.val pos
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt ((left.digit i hi).1 rfl).1,
    Nat.mod_eq_of_lt ((right.digit i hj).1 rfl).1] at value)

private theorem scalar_value {x : F}
    (valid : x.val < 0x110000 ∧ (x.val < 0xd800 ∨ 0xe000 ≤ x.val)) :
    (Char.ofNat x.val).toNat = x.val := by
  have scalar : Nat.isValidChar x.val := by
    unfold Nat.isValidChar
    omega
  rw [Char.ofNat, dite_eq_left scalar]
  exact UInt32.toNat_ofNatLT

private theorem string_payload_eq {log : Log} {countA countB : F} {a b xs ys : Digest}
    (left : Terminal log 10 countA a xs) (right : Terminal log 10 countB b ys)
    (eq : stringValue xs = stringValue ys) : xs = ys := by
  have chars := congrArg String.toList eq
  simp only [stringValue, String.toList_ofList] at chars
  have len : xs.length = ys.length := by simpa only [List.length_map] using congrArg List.length chars
  apply List.ext_getElem len
  intro i hi hj
  have pos := congrArg (fun cs : List Char => cs[i]?) chars
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at pos
  have value := congrArg Char.toNat pos
  exact Fin.ext (by rwa [scalar_value ((left.digit i hi).2 rfl),
    scalar_value ((right.digit i hj).2 rfl)] at value)

/-- A checked literal opening retains the canonical payload and the blocks
that were absorbed. It is independent of expression indices and batches. -/
inductive Opens (log : Log) : ConLeche.Literal → Digest → Prop where
  | nat {count : F} {digest xs : Digest} :
      Terminal log 9 count digest xs → PackedOpening log 24 count digest xs →
      Opens log (.natVal (Core.Arithmetic.decode (natDigits xs))) digest
  | string {count : F} {digest xs : Digest} :
      Terminal log 10 count digest xs → PackedOpening log 25 count digest xs →
      Opens log (.strVal (stringValue xs)) digest

theorem Opens.unique {log : Log} (functional : Functional log)
    {l : ConLeche.Literal} {a b : Digest} (left : Opens log l a) (right : Opens log l b) : a = b := by
  -- Generalize the second literal before eliminating the indexed opening.
  have compare {l₁ l₂ : ConLeche.Literal} (left : Opens log l₁ a) (right : Opens log l₂ b)
      (same : l₁ = l₂) : a = b := by
    cases left with
    | @nat countA _ xs left packedA =>
      cases right with
      | @nat countB _ ys right packedB =>
        have payload := nat_payload_eq left right (ConLeche.Literal.natVal.inj same)
        subst ys
        have count : countA = countB := Fin.ext (left.opening.length.symm.trans right.opening.length)
        subst countB
        exact packedA.unique functional packedB
      | string => cases same
    | @string countA _ xs left packedA =>
      cases right with
      | nat => cases same
      | @string countB _ ys right packedB =>
        have payload := string_payload_eq left right (ConLeche.Literal.strVal.inj same)
        subst ys
        have count : countA = countB := Fin.ext (left.opening.length.symm.trans right.opening.length)
        subst countB
        exact packedA.unique functional packedB
  exact compare left right rfl

/-- Select the digest from the shared log, using the literal as the only
input. The default is used when the log contains no such opening. -/
noncomputable def digest (log : Log) (l : ConLeche.Literal) : Digest := by
  classical
  exact if h : ∃ d, Opens log l d then h.choose else zero

theorem Opens.digest_eq {log : Log} (functional : Functional log)
    {l : ConLeche.Literal} {words : Digest} (opening : Opens log l words) :
    words = digest log l := by
  have existsOpening : ∃ d, Opens log l d := ⟨words, opening⟩
  rw [digest, dite_eq_left existsOpening]
  exact opening.unique functional existsOpening.choose_spec

end VLean.K.Nested.LiteralHash
