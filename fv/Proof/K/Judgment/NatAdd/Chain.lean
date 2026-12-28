import Proof.K.Judgment.NatAdd.ChainRows

/-! A unit NatAdd request gives a Core digit-addition derivation by
induction on its prefix length. The recursive request of AIR 224 has
the same three literal IDs and a prefix one digit shorter. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatAdd
open Swirl Expressions Core.Arithmetic
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {events : List Event} {r : Frame}

private theorem ChainRow.stepEq (h : ChainRow events r) (on : cell r.cur 1 = 1)
    {lhs rhs : Swirl.Expr} (mem : .zero (c 1 *ₑ (lhs -ₑ rhs)) ∈ chainRequirements) :
    total #[] r lhs = total #[] r rhs := by
  have eq := h.zeroAt mem
  simp only [total, on, Fin.one_mul] at eq
  grind

private theorem ChainRow.bit (h : ChainRow events r) (on : cell r.cur 1 = 1)
    {i : Nat} (mem : .zero (c 1 *ₑ (c i *ₑ (k (-1) +ₑ c i))) ∈ chainRequirements) :
    cell r.cur i = 0 ∨ cell r.cur i = 1 := by
  have eq := h.zeroAt mem
  simp only [total, on, Fin.one_mul] at eq
  apply (babyBear_bit _)
  have diff : (-1 : F) + cell r.cur i = cell r.cur i - 1 := by grind
  rwa [diff] at eq

private theorem step_digit (h : ChainRow events r) (on : cell r.cur 1 = 1)
    (d : DigitRead) (mem : ∀ q ∈ d.requirements, q ∈ chainRequirements)
    {digits : Digits} {count : F} (length : digits.length = count.val)
    (countSmall : count.val < 2 ^ 28)
    (upper : total #[] r d.upper = cell r.cur 32 - count)
    (read : ((95, [cell r.cur d.id, cell r.cur 32, cell r.cur d.value]), (1 : F)) ∈ events →
      digit digits (cell r.cur 32).val = (cell r.cur d.value).val) :
    digit digits (cell r.cur 32).val = (cell r.cur d.value).val := by
  have cases := h.bit on (i := d.bit) (mem _ (by simp [DigitRead.requirements]))
  have cmp : cell r.cur (d.bit+1) = cell r.cur d.bit :=
    (h.stepEq on (lhs := c d.bit) (rhs := c (d.bit+1))
      (mem _ (by simp [DigitRead.requirements]))).symm
  have req : cell r.cur (d.bit+6) = cell r.cur d.bit :=
    (h.stepEq on (lhs := c d.bit) (rhs := c (d.bit+6))
      (mem _ (by simp [DigitRead.requirements]))).symm
  rcases cases with off | active
  · have offGate : total #[] r (c 1 *ₑ (k 1 +ₑ c (d.bit+1) *ₑ k (-1))) = 1 := by
      simp only [total, on, cmp, off, Fin.zero_mul, Fin.add_zero, Fin.one_mul]
    have gap := h.splitAt (gate := c 1 *ₑ (k 1 +ₑ c (d.bit+1) *ₑ k (-1)))
      (value := d.upper) (lo := d.bit+4) (hi := d.bit+5)
      (mem _ (by simp [DigitRead.requirements])) offGate
    have le := le28 countSmall gap upper
    have zero := h.zeroAt (poly := (c 1 *ₑ (k 1 +ₑ c (d.bit+6) *ₑ k (-1))) *ₑ c d.value)
      (mem _ (by simp [DigitRead.requirements]))
    simp only [total, on, req, off, Fin.zero_mul, Fin.add_zero, Fin.one_mul] at zero
    rw [zero, digit, List.getElem?_eq_none (by omega)]
    rfl
  · apply read
    exact h.requestAt (bus := 95) (cols := [d.id,32,d.value]) (gate := c 1 *ₑ c (d.bit+6))
      (mem _ (by simp [DigitRead.requirements])) (by simp only [total, on, req, active, Fin.one_mul])

private theorem digitBound (xs : Digits) (i : Nat) : digit xs i < base :=
  (xs[i]?.getD 0).isLt

private theorem field_sum {a b s carry next : F}
    (ha : a.val < base) (hb : b.val < base) (hs : s.val < base)
    (hc : carry.val ≤ 1) (hn : next.val ≤ 1)
    (eq : carry + a + b = s + next * (16777216 : F)) :
    a.val + b.val + carry.val = s.val + next.val * base := by
  unfold base at ha hb hs ⊢
  have val := congrArg Fin.val eq
  simp only [Fin.val_add, Fin.val_mul] at val
  change ((carry.val + a.val) % 2013265921 + b.val) % 2013265921 =
    (s.val + (next.val * 16777216) % 2013265921) % 2013265921 at val
  rw [Nat.mod_eq_of_lt (by omega : carry.val + a.val < 2013265921),
    Nat.mod_eq_of_lt (by omega : carry.val + a.val + b.val < 2013265921),
    Nat.mod_eq_of_lt (by omega : next.val * 16777216 < 2013265921),
    Nat.mod_eq_of_lt (by omega : s.val + next.val * 16777216 < 2013265921)] at val
  omega

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {log : J0.Log}
  {dec : Decoders}

theorem addition_of_request
    (store : Application.Store key params pvs heights traces events (Literals.decoders key params events dec))
    (chain : checkChain key = true) (literals : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {a b sum length carry : F}
    (sent : ((96, [a,b,sum,length,carry]), (1 : F)) ∈ events) :
    let d := Literals.decoders key params events dec
    carry.val ≤ 1 ∧ NatAdd (literalAt d traces a).digits (literalAt d traces b).digits
      (literalAt d traces sum).digits length.val (decide (carry.val = 1)) := by
  let d := Literals.decoders key params events dec
  suffices ∀ n : Nat, ∀ {length carry : F}, length.val = n →
      ((96, [a,b,sum,length,carry]), (1 : F)) ∈ events →
      carry.val ≤ 1 ∧ NatAdd (literalAt d traces a).digits (literalAt d traces b).digits
        (literalAt d traces sum).digits n (decide (carry.val = 1)) from this _ rfl sent
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro length carry lengthEq sent
    obtain ⟨r, row, ⟨_, nil⟩ | ⟨on, step⟩⟩ := chain_origin store.batch chain sent
    · simp only [List.cons.injEq, and_true] at nil
      obtain ⟨_, _, _, rfl, rfl⟩ := nil
      subst n
      exact ⟨by decide, .nat_add_nil⟩
    · simp only [List.cons.injEq, and_true] at step
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := step
      let v := cell r.cur
      have indexSmall : (v 32).val < 2 ^ 28 :=
        row.splitAt (gate := c 1) (value := c 32) (lo := 33) (hi := 34) (by decide) on
      have succEq := valAddOne indexSmall
      change (1 + v 32).val = n at lengthEq
      have lower : (v 32).val < n := by omega
      have prior := row.requestAt (bus := 96) (cols := [2,11,38,32,20]) (gate := c 1)
        (by decide) on
      obtain ⟨prevBound, prev⟩ := ih (v 32).val lower rfl prior
      have nextBit := row.bit on (i := 35) (by decide)
      have nextBound : (cell r.cur 35).val ≤ 1 := by
        rcases nextBit with z | o
        · rw [z]; decide
        · rw [o]; decide
      have aRecord := row.requestAt (bus := 3) (cols := List.range' 2 9)
        (gate := c 1) (by decide) on
      have bRecord := row.requestAt (bus := 3) (cols := List.range' 11 9)
        (gate := c 1) (by decide) on
      have sRecord := row.requestAt (bus := 3) (cols := List.range' 38 9)
        (gate := c 1) (by decide) on
      change ((3, [v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10]), (1 : F)) ∈ events at aRecord
      change ((3, [v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19]), (1 : F)) ∈ events at bRecord
      change ((3, [v 38, v 39, v 40, v 41, v 42, v 43, v 44, v 45, v 46]), (1 : F)) ∈ events at sRecord
      have tag3 : v 3 = 9 := row.stepEq on (lhs := c 3) (rhs := k 9) (by decide)
      rw [tag3] at aRecord
      have tag12 : v 12 = 9 := row.stepEq on (lhs := c 12) (rhs := k 9) (by decide)
      rw [tag12] at bRecord
      have tag39 : v 39 = 9 := row.stepEq on (lhs := c 39) (rhs := k 9) (by decide)
      rw [tag39] at sRecord
      obtain ⟨_, aLength, aSmall⟩ := literal_of_record store literals aRecord
      obtain ⟨_, bLength, bSmall⟩ := literal_of_record store literals bRecord
      obtain ⟨_, sLength, sSmall⟩ := literal_of_record store literals sRecord
      have da : digit (literalAt d traces (v 2)).digits (v 32).val = (v 23).val :=
        step_digit row on digitA
          (by intro q mem; simp only [chainRequirements, stepRequirements, List.mem_append]; tauto)
          aLength aSmall (by simp only [digitA, total]; grind)
          (digit_of_record store literals commit compress good aRecord)
      have db : digit (literalAt d traces (v 11)).digits (v 32).val = (v 26).val :=
        step_digit row on digitB
          (by intro q mem; simp only [chainRequirements, stepRequirements, List.mem_append]; tauto)
          bLength bSmall (by simp only [digitB, total]; grind)
          (digit_of_record store literals commit compress good bRecord)
      have ds : digit (literalAt d traces (v 38)).digits (v 32).val = (v 29).val :=
        step_digit row on digitSum
          (by intro q mem; simp only [chainRequirements, stepRequirements, List.mem_append]; tauto)
          sLength sSmall (by simp only [digitSum, total]; grind)
          (digit_of_record store literals commit compress good sRecord)
      have fieldEq : v 20 + v 23 + v 26 = v 29 + v 35 * (16777216 : F) :=
        row.stepEq on (lhs := c 20 +ₑ c 23 +ₑ c 26) (rhs := c 29 +ₑ c 35 *ₑ k 16777216) (by decide)
      have eq := field_sum (by rw [← da]; exact digitBound _ _)
        (by rw [← db]; exact digitBound _ _) (by rw [← ds]; exact digitBound _ _)
        prevBound nextBound fieldEq
      have toBool (x : F) (bound : x.val ≤ 1) : (decide (x.val = 1)).toNat = x.val := by
        by_cases one : x.val = 1
        · simp [one]
        · have zero : x.val = 0 := by omega
          simp [zero]
      change (v 35).val ≤ 1 ∧ NatAdd _ _ _ n (decide ((v 35).val = 1))
      rw [← lengthEq, succEq]
      refine ⟨nextBound, .nat_add_snoc _ _ _ prev ?_⟩
      rwa [da, db, ds, toBool _ prevBound, toBool _ nextBound]

end VLean.K.Judgment.NatAdd
