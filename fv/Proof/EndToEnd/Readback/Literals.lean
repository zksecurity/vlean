import Proof.EndToEnd.Readback.Levels
import Proof.K.Literals.Payload

/-! The length counts the six inline fields and any following eight-limb
blocks. The final block's padding is outside that count. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open J0.Encoding (unpack)
open private preimage limbs packed chunks digits codePoints from Proof.EndToEnd.Encoder.Term
open private resolves from Proof.EndToEnd.Readback.Levels
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
variable {log : J0.Log} {ds : Array Digest} {s f : Schedule}

private theorem prefixed {xs : List Nat} {n : Nat} {front rest : List F}
    (len : front.length = n)
    (inline : ∀ i (hi : i < front.length), i < xs.length → front[i] = ofNat (xs[i]?.getD 0))
    (suffix : ((xs.drop n).map ofNat) <+: rest) :
    xs.map ofNat <+: front ++ rest := by
  subst n
  obtain ⟨le, atIndex⟩ := List.prefix_iff_getElem.mp suffix
  simp only [List.length_map, List.length_drop] at le
  refine List.prefix_iff_getElem.mpr ⟨by simp; omega, ?_⟩
  intro i hi
  have lt : i < xs.length := by simpa using hi
  by_cases first : i < front.length
  · rw [List.getElem_append_left first, inline i first lt]
    simp [lt]
  · have right := atIndex (i - front.length) (by simp; omega)
    rw [List.getElem_append_right (by omega)]
    simpa [Nat.add_sub_of_le (show front.length ≤ i by omega)] using right

private theorem chunks_prefix {xs : List Nat} {blocks : List Digest} {fuel : Nat}
    (enough : xs.length ≤ fuel * 8)
    (run : (chunks fuel xs).mapM (Payload.resolve ds) = some blocks) :
    xs.map ofNat <+: (blocks.map unpack).flatten := by
  induction fuel generalizing xs blocks with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty]
  | succ fuel ih =>
    by_cases empty : xs = []
    · simp [empty]
    have unfoldChunk : chunks (fuel + 1) xs =
        .immediate (limbs (xs.take 8)) :: chunks fuel (xs.drop 8) := by
      cases xs <;> first | contradiction | rfl
    rw [unfoldChunk, List.mapM_cons] at run
    obtain ⟨d, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨tail, more, last⟩ := Option.bind_eq_some_iff.mp rest
    have same : limbs (xs.take 8) = d := Option.some.inj first
    have data : d :: tail = blocks := Option.some.inj last
    rw [← data, ← same, List.map_cons, List.flatten_cons]
    refine prefixed (n := 8) (by simp [unpack]) ?_ (ih (by simp; omega) more)
    intro i hi lt
    simp [unpack, limbs]

private theorem resolve_blocks {refs : List Ref} {tail : List Payload} {all : List Digest}
    (data : (refs.map Payload.ref ++ tail).mapM (Payload.resolve ds) = some all) :
    ∃ bs, tail.mapM (Payload.resolve ds) = some bs ∧
      all.map unpack = refs.map (digestAt ds) ++ bs.map unpack := by
  rw [List.mapM_append] at data
  obtain ⟨front, first, rest⟩ := Option.bind_eq_some_iff.mp data
  obtain ⟨blocks, payload, eq⟩ := Option.bind_eq_some_iff.mp rest
  have split : front ++ blocks = all := Option.some.inj eq
  exact ⟨blocks, payload, by rw [← split, List.map_append, resolves first]⟩

/-- Names and literals share the same packed header. A name also carries
the parent digest between the header and the trailing data. -/
theorem logged_packed_refs {tag : Nat} {xs : List Nat} {i : Ref} {refs : List Ref}
    (built : (packed tag xs refs).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ (ofNat xs.length).val = xs.length ∧
      ∃ inline rest, J0.Absorb log J0.zero
        ((ofNat tag :: ofNat xs.length :: inline) :: (refs.map (digestAt ds) ++ rest))
        (digestAt ds i) ∧
      (inline ++ rest.flatten).take (ofNat xs.length).val = xs.map ofNat := by
  have bound : xs.length < 2 ^ 30 := by
    obtain ⟨_, _, step, _⟩ := build_bind_iff.mp built
    simp only [preimage] at step
    obtain ⟨_, _, _, run⟩ := build_bind_iff.mp step
    obtain ⟨_, _, ok, _⟩ := build_bind_iff.mp run
    by_contra bad
    have no : small xs.length = false := decide_eq_false bad
    simp [no, require] at ok
  have size : (ofNat xs.length).val = xs.length :=
    Nat.mod_eq_of_lt (by omega : xs.length < 2013265921)
  unfold packed at built
  obtain ⟨before, allBlocks, out, data, output, hash⟩ :=
    Logged.emit built h
  obtain ⟨blocks, payload, split⟩ := resolve_blocks data
  rw [split] at hash
  let inline := List.ofFn fun i : Fin 6 => ofNat (xs[i.val]?.getD 0)
  have hdr : unpack (limbs (tag :: xs.length :: xs.take 6)) =
      ofNat tag :: ofNat xs.length :: inline := by
    apply List.ext_getElem (by simp [unpack, inline])
    intro i hi hj
    have lt : i < 8 := by simpa [unpack] using hi
    interval_cases i <;> simp [unpack, limbs, inline]
  refine ⟨before, size, inline, blocks.map unpack, ?_, ?_⟩
  · rw [← hdr]
    exact (by simpa only [digestAt, output, Option.getD_some] using hash)
  · have matchesData : xs.map ofNat <+: inline ++ (blocks.map unpack).flatten :=
      prefixed (n := 6) (by simp [inline]) (by intros; simp only [inline, List.getElem_ofFn])
        (chunks_prefix (by omega) payload)
    obtain ⟨pad, eq⟩ := matchesData
    change (inline ++ (blocks.map unpack).flatten).take (ofNat xs.length).val = _
    rw [size, ← eq]
    simp

private theorem logged_packed {tag : Nat} {xs : List Nat} {i : Ref}
    (built : (packed tag xs []).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ K.Literals.Opening log (ofNat tag) (ofNat xs.length)
      (digestAt ds i) (xs.map ofNat) := by
  obtain ⟨before, size, inline, rest, hash, eq⟩ := logged_packed_refs built h
  exact ⟨before, ⟨inline, rest, hash, eq⟩, by simp [size]⟩

private theorem decode_digits (n : Nat) :
    Core.Arithmetic.decode (K.Literals.natDigits ((digits n).map ofNat)) = n := by
  rw [digits]
  split
  · subst n; rfl
  · rw [List.map_cons, K.Literals.natDigits, List.map_cons, Core.Arithmetic.decode]
    have ih := decode_digits (n / 2^24)
    rw [K.Literals.natDigits] at ih
    rw [ih]
    have h : (ofNat (n % 2^24)).val = n % 2^24 :=
      Nat.mod_eq_of_lt (by omega : n % 2^24 < 2013265921)
    change (ofNat (n % 2^24)).val % 2^24 + 2^24 * (n / 2^24) = n
    rw [h, Nat.mod_mod, Nat.mod_add_div]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem decode_string (s : String) :
    K.Literals.stringValue ((codePoints s).map ofNat) = s := by
  have one (c : Char) : Char.ofNat (ofNat c.toNat).val = c := by
    have val : Char.isValidCharNat c.toNat := c.valid
    unfold Char.isValidCharNat at val
    have h : (ofNat c.toNat).val = c.toNat :=
      Nat.mod_eq_of_lt (by omega : c.toNat < 2013265921)
    rw [h, Char.ofNat_toNat]
  simp [K.Literals.stringValue, codePoints, Function.comp_def, one]

theorem read_nat {i : Ref} {n : Nat} (good : ¬J0.Bad log)
    (built : (packed 24 (digits n) []).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ K.Literals.natReference log (digestAt ds i) = n ∧
      ∃ tail rest, J0.Absorb log J0.zero ((24 :: tail) :: rest) (digestAt ds i) := by
  obtain ⟨before, opened⟩ := logged_packed built h
  exact ⟨before, (K.Literals.Opening.natReference_eq opened good).trans (decode_digits n),
    opened.tagged⟩

theorem read_string {i : Ref} {str : String} (good : ¬J0.Bad log)
    (built : (packed 25 (codePoints str) []).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ K.Literals.stringReference log (digestAt ds i) = str ∧
      ∃ tail rest, J0.Absorb log J0.zero ((25 :: tail) :: rest) (digestAt ds i) := by
  obtain ⟨before, opened⟩ := logged_packed built h
  exact ⟨before, (K.Literals.Opening.stringReference_eq opened good).trans (decode_string str),
    opened.tagged⟩

end VLean.EndToEnd.Encoder
