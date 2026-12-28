import Proof.K.Load.Varint
import Batteries.Tactic.OpenPrivate

/-! Base-64 digits packed into one number. A segment of an encoded AIR is a
natural number that holds its characters in order, below a leading 1 that
marks the end. The kernel divides such numbers in one step, so a segment is
read without expanding an array or a string. -/

set_option autoImplicit false

namespace VLean.K.Load

open private readNat digit from Proof.K.Encoding
open private scanDigits from Proof.K.Load.Varint

/-- The code of the character for a digit, from the packed alphabet. -/
def code (d : Nat) : Nat :=
  Nat.mod (Nat.shiftRight
    0x5f2d7a797877767574737271706f6e6d6c6b6a6968676665646362615a595857565554535251504f4e4d4c4b4a49484746454443424139383736353433323130
    (Nat.mul 8 d)) 256

def symbol (d : Nat) : Char := Char.ofNat (code d)
def byte (d : Nat) : UInt8 := UInt8.ofNat (code d)

private theorem symbol_encode : ∀ d < 64, String.utf8EncodeChar (symbol d) = [byte d] := by
  decide +kernel

private theorem digit_byte : ∀ d < 64, digit (byte d) = some d := by
  decide +kernel

/-- The low `n` digits of `s`, least significant first. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => s % 64 :: digits n (s / 64)

theorem digits_lt (n s : Nat) : ∀ d ∈ digits n s, d < 64 := by
  induction n generalizing s with
  | zero => intro d h; cases h
  | succ n ih =>
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ d h

/-- Two segments, each below its own end mark, concatenate. -/
theorem digits_append (a b x y : Nat) :
    digits (a + b) (x % 64 ^ a + 64 ^ a * y) = digits a x ++ digits b y := by
  induction a generalizing x with
  | zero => simp [digits, Nat.mod_one]
  | succ a ih =>
    have split : x % 64 ^ (a + 1) + 64 ^ (a + 1) * y =
        x % 64 + 64 * (x / 64 % 64 ^ a + 64 ^ a * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (64 ^ a) 64, Nat.mod_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    rw [Nat.succ_add]
    simp only [digits, List.cons_append]
    rw [split, ← ih (x / 64)]
    congr 1
    · omega
    · congr 1; omega

/-- A segment and its length. -/
abbrev Piece := Nat × Nat

def unpack (ps : List Piece) : List Nat := ps.flatMap fun p => digits p.1 p.2

/-- All segments as one number, and its length. -/
def join : List Piece → Piece
  | [] => (0, 0)
  | p :: ps => (Nat.add p.1 (join ps).1,
      Nat.add (Nat.mod p.2 (Nat.pow 64 p.1)) (Nat.mul (Nat.pow 64 p.1) (join ps).2))

theorem unpack_join (ps : List Piece) : unpack ps = digits (join ps).1 (join ps).2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [unpack, List.flatMap_cons] at ih ⊢
    rw [ih]
    exact (digits_append p.1 (join ps).1 p.2 (join ps).2).symm

/-- Equality of the joined numbers proves that two ways of cutting the same
text into segments have the same digits. -/
theorem unpack_congr {ps qs : List Piece}
    (same : (Nat.beq (join ps).1 (join qs).1 && Nat.beq (join ps).2 (join qs).2) = true) :
    unpack ps = unpack qs := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at same
  rw [unpack_join, unpack_join, same.1, same.2]

theorem unpack_lt (ps : List Piece) : ∀ d ∈ unpack ps, d < 64 := by
  intro d h
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
  exact digits_lt _ _ d h

/-- The segment as a character string, in a form that the kernel compares with
a string literal one character at a time. -/
def text (ps : List Piece) : String := String.ofList ((unpack ps).map symbol)

private theorem toByteArray_toList (bs : List UInt8) : bs.toByteArray.data.toList = bs := by
  simp

private theorem text_bytes (ps : List Piece) :
    (text ps).toUTF8.data.toList = (unpack ps).map byte := by
  have h : ∀ ds : List Nat, (∀ d ∈ ds, d < 64) →
      (ds.map symbol).flatMap String.utf8EncodeChar = ds.map byte := by
    intro ds hd
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.flatMap_cons, symbol_encode d (hd d List.mem_cons_self),
        ih fun x hx => hd x (List.mem_cons_of_mem _ hx)]
      rfl
  change (String.ofList _).toByteArray.data.toList = _
  rw [String.toByteArray_ofList, List.utf8Encode, toByteArray_toList]
  exact h _ (unpack_lt ps)

/-- The bytes of an AIR whose string chunks are the given groups of segments. -/
theorem bytes_of_groups (groups : List (List Piece)) :
    ((groups.map text).toArray.foldl (fun acc chunk => acc ++ chunk.toUTF8) ByteArray.empty).data.toList =
      (unpack groups.flatten).map byte := by
  have h : ∀ (groups : List (List Piece)) (acc : ByteArray),
      ((groups.map text).foldl (fun acc chunk => acc ++ chunk.toUTF8) acc).data.toList =
        acc.data.toList ++ (unpack groups.flatten).map byte := by
    intro groups
    induction groups with
    | nil => intro acc; simp [unpack]
    | cons g gs ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, ih, ByteArray.data_append, Array.toList_append, text_bytes]
      simp [unpack, List.flatMap_append]
  rw [List.foldl_toArray, h]
  rfl

/-! ## Reading a number -/

/-- The segment with the given digits, below its end mark. -/
def pack : List Nat → Nat
  | [] => 1
  | d :: ds => d + 64 * pack ds

theorem pack_pos (ds : List Nat) : pack ds ≠ 0 := by
  induction ds with
  | nil => decide
  | cons d ds ih => simp only [pack]; omega

theorem pack_digits (n s : Nat) (marked : s / 64 ^ n = 1) : pack (digits n s) = s := by
  induction n generalizing s with
  | zero => simpa [digits, pack] using marked.symm
  | succ n ih =>
    rw [digits, pack, ih _ (by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]; exact marked)]
    omega

/-- Read one varint from the segment `s` and continue with its value and the
rest of the segment. Reading into the end mark fails. -/
def token {α : Type} (fuel s value factor : Nat) (next : Nat → Nat → Option α) : Option α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option α) (fun _ _ _ => none)
    (fun _ again s value factor =>
      bif Nat.beq (Nat.div s 64) 0 then none
      else bif Nat.ble (Nat.mod s 64) 31 then
        next (Nat.add value (Nat.mul (Nat.mod s 64) factor)) (Nat.div s 64)
      else again (Nat.div s 64) (Nat.add value (Nat.mul (Nat.sub (Nat.mod s 64) 32) factor))
        (Nat.mul factor 32))
    fuel s value factor

/-- The bytes that the production reader has left at the position `pos`. -/
def Left (data : ByteArray) (pos : Nat) (bytes : List UInt8) : Prop :=
  data.data.toList.drop pos = bytes ∧ pos ≤ data.data.toList.length

theorem Left.done {data : ByteArray} {pos : Nat} (h : Left data pos []) : pos = data.size := by
  have := List.drop_eq_nil_iff.mp h.1
  exact Nat.le_antisymm h.2 this

/-- The production reader's position `pos` is at the start of the segment `s`,
and `rest` follows the segment. -/
def At (data : ByteArray) (pos s : Nat) (rest : List UInt8) : Prop :=
  ∃ ds : List Nat, (∀ d ∈ ds, d < 64) ∧ pack ds = s ∧ Left data pos (ds.map byte ++ rest)

/-- The length of a segment agrees with the position of its end mark. -/
def marked (p : Piece) : Bool := Nat.beq (Nat.div p.2 (Nat.pow 64 p.1)) 1

theorem At.start {data : ByteArray} {pos : Nat} {p : Piece} {rest : List UInt8}
    (mark : marked p = true)
    (h : Left data pos ((digits p.1 p.2).map byte ++ rest)) : At data pos p.2 rest :=
  ⟨digits p.1 p.2, digits_lt _ _, pack_digits _ _ (Nat.beq_eq.mp mark), h⟩

theorem At.finish {data : ByteArray} {pos : Nat} {rest : List UInt8} (h : At data pos 1 rest) :
    Left data pos rest := by
  obtain ⟨ds, _, one, h⟩ := h
  cases ds with
  | nil => exact h
  | cons d ds => have := pack_pos ds; simp only [pack] at one; omega

private theorem scan_drop (all : List UInt8) (fuel value factor pos v stop : Nat) (rest : List UInt8)
    (scan : scanDigits fuel value factor (all.drop pos, pos) = some (v, rest, stop)) :
    rest = all.drop stop ∧ stop ≤ all.length := by
  induction fuel generalizing value factor pos with
  | zero => simp [scanDigits] at scan
  | succ fuel ih =>
    cases h : all.drop pos with
    | nil => rw [h] at scan; simp [scanDigits] at scan
    | cons b bytes =>
      have tail : bytes = all.drop (pos + 1) := by
        rw [← List.drop_drop, h]; rfl
      have inside : pos + 1 ≤ all.length := by
        have := congrArg List.length h
        rw [List.length_drop, List.length_cons] at this
        omega
      rw [h] at scan
      cases hd : digit b with
      | none => simp [scanDigits, hd] at scan
      | some d =>
        by_cases small : d < 32
        · simp [scanDigits, hd, small] at scan
          obtain ⟨_, rfl, rfl⟩ := scan
          exact ⟨tail, inside⟩
        · simp [scanDigits, hd, small] at scan
          rw [tail] at scan
          exact ih _ _ _ scan

private theorem scan_token {α : Type} (fuel value factor : Nat) (ds : List Nat) (rest : List UInt8)
    (pos : Nat) (next : Nat → Nat → Option α) (r : α) (hd : ∀ d ∈ ds, d < 64)
    (run : token fuel (pack ds) value factor next = some r) :
    ∃ v es stop, (∀ d ∈ es, d < 64) ∧ next v (pack es) = some r ∧
      scanDigits fuel value factor (ds.map byte ++ rest, pos) = some (v, es.map byte ++ rest, stop) := by
  induction fuel generalizing value factor ds pos with
  | zero => cases run
  | succ fuel ih =>
    cases ds with
    | nil => cases run
    | cons d ds =>
      have hlt := hd d List.mem_cons_self
      have hds := fun x hx => hd x (List.mem_cons_of_mem _ hx)
      have low : Nat.mod (pack (d :: ds)) 64 = d := by change (d + 64 * pack ds) % 64 = d; omega
      have high : Nat.div (pack (d :: ds)) 64 = pack ds := by
        change (d + 64 * pack ds) / 64 = pack ds; omega
      simp only [token] at run
      rw [low, high] at run
      have ne : Nat.beq (pack ds) 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact pack_pos ds
      rw [ne, Bool.cond_false] at run
      by_cases small : d < 32
      · rw [show Nat.ble d 31 = true from Nat.ble_eq.mpr (by omega), Bool.cond_true] at run
        refine ⟨_, ds, pos + 1, hds, run, ?_⟩
        simp only [List.map_cons, List.cons_append, scanDigits, digit_byte d hlt, Option.bind_eq_bind,
          Option.bind_some, small, ite_true]
        rw [Nat.mod_eq_of_lt small]
        rfl
      · have big : Nat.ble d 31 = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        rw [big, Bool.cond_false] at run
        obtain ⟨v, es, stop, he, hn, scan⟩ := ih _ _ ds (pos + 1) hds run
        refine ⟨v, es, stop, he, hn, ?_⟩
        simp only [List.map_cons, List.cons_append, scanDigits, digit_byte d hlt, Option.bind_eq_bind,
          Option.bind_some, small, ite_false]
        rw [show d % 32 = d - 32 by omega]
        exact scan

/-- Read a varint of the production format from the segment `s`. -/
def read {α : Type} (s : Nat) (next : Nat → Nat → Option α) : Option α := token 13 s 0 1 next

/-- A successful segment read is a successful read of the production reader. -/
theorem read_sound {α : Type} {data : ByteArray} {pos s : Nat} {rest : List UInt8}
    {next : Nat → Nat → Option α} {r : α} (here : At data pos s rest) (run : read s next = some r) :
    ∃ v s' pos', (readNat data).run pos = some (v, pos') ∧ At data pos' s' rest ∧
      next v s' = some r := by
  obtain ⟨ds, hd, rfl, drop⟩ := here
  obtain ⟨v, es, stop, he, hn, scan⟩ := scan_token 13 0 1 ds rest pos next r hd run
  rw [← drop.1] at scan
  have ⟨left, inside⟩ := scan_drop _ _ _ _ _ _ _ _ scan
  refine ⟨v, pack es, stop, ?_, ⟨es, he, rfl, left.symm, inside⟩, hn⟩
  rw [readNat_run_eq_scanNat, scanNat, scan]
  rfl

end VLean.K.Load
