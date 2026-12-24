import Proof.K.Literals.Segments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
namespace VLean.K.Literals
open Swirl J0 Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {s : Site}

def ValidDigit (kind count pos : Nat) (x : F) : Prop :=
  (kind = 9 → x.val < Core.Arithmetic.base ∧ (pos + 1 = count → x ≠ 0)) ∧
  (kind = 10 → x.val < 0x110000 ∧ (x.val < 0xd800 ∨ 0xe000 ≤ x.val))

private def Site.startField (s : Site) (r : Frame) : F :=
  if s = .header then 0 else cell r.cur 14

private theorem startField_val : (s.startField r).val = s.start r := by
  cases s <;> rfl

theorem position_val {i : Nat} (hi : i < s.width) (hs : s.start r < 2 ^ 28) :
    (total params r (s.position i)).val = s.start r + i := by
  have iSmall : i < 8 := by cases s <;> simp [Site.width] at hi <;> omega
  have hn : (Swirl.ofNat i).val = i := Nat.mod_eq_of_lt (by omega)
  cases s
  · simpa only [Site.position, ite_true, total, Site.start, Nat.zero_add] using hn
  · by_cases eq : i = 0
    · simp [eq, Site.position, Site.start, total]
    · simp only [Site.position, reduceCtorEq, ite_false, eq, total, Site.start]
      have sumSmall : (Swirl.ofNat i).val + (cell r.cur 14).val < 2013265921 := by
        rw [hn]
        change (cell r.cur 14).val < 2 ^ 28 at hs
        omega
      rw [add_small sumSmall, hn, Nat.add_comm]

private theorem position_eq {i : Nat} :
    total params r (s.position i) = Swirl.ofNat i + s.startField r := by
  cases s
  · simp [Site.position, Site.startField, total]
  · by_cases h : i = 0 <;> simp [Site.position, Site.startField, h, total, Swirl.ofNat]

private theorem before_eq {i : Nat} :
    total params r (s.before i) = cell r.cur 3 - total params r (s.position i) - 1 := by
  have add : Swirl.ofNat (i + 1) = Swirl.ofNat i + 1 := by
    apply Fin.ext
    change (i + 1) % 2013265921 = (i % 2013265921 + 1) % 2013265921
    exact Nat.add_mod i 1 2013265921
  rw [position_eq]
  cases s <;> simp only [Site.before, Site.startField, ite_true, reduceCtorEq, ite_false,
    total_minus, total, add] <;> grind

private theorem after_eq {i : Nat} :
    total params r (s.after i) = total params r (s.position i) - cell r.cur 3 := by
  cases s
  · by_cases h : i = 0 <;>
      simp only [Site.position, Site.after, h, ite_true, ite_false, total_minus, total, Swirl.ofNat]; grind
  · simp only [Site.after, reduceCtorEq, ite_false, total_minus, total]

/-- Every digit site either provides the indicated kind at an in-range
position or has zero multiplicity. For natural digits the final used
site is nonzero. -/
theorem Active.digitFacts (h : Active key params events s a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    (hs : s.start r < 2 ^ 28) (hc : (cell r.cur 3).val < 2 ^ 28)
    {i : Nat} (hi : i < s.width) :
    let d := s.digitCol i
    let pos := s.start r + i
    (pos < (cell r.cur 3).val →
      ValidDigit (cell r.cur 2).val (cell r.cur 3).val pos (cell r.cur d)) ∧
    (∀ nat : Bool, cell r.cur (d + if nat then 26 else 25) ≠ 0 →
      pos < (cell r.cur 3).val ∧ cell r.cur 2 = (if nat then 9 else 10)) := by
  dsimp only
  let d := s.digitCol i
  let used := c (d + 2)
  let pad := minus live used
  let nat := c (d + 9)
  let scalar := minus used nat
  let high := c (d + 15)
  let lastGate := c (d + 22)
  obtain ⟨zero, splitBound⟩ := h.digitReq checked bounds hi
  have z {poly : Swirl.Expr} (mem : Requirement.zero poly ∈ s.digitRequirements i) :=
    zero poly mem
  have pos := position_val (r := r) (params := params) hi hs
  have posSmall : (total params r (s.position i)).val < 2 ^ 28 + 8 := by
    rw [pos]
    have iSmall : i < 8 := by cases s <;> simp [Site.width] at hi <;> omega
    omega
  have toLt (diff : F) (bound : diff.val < 2^28)
      (eq : diff = cell r.cur 3 - total params r (s.position i) - 1) :
      s.start r + i < (cell r.cur 3).val := by
    let left := total params r (s.position i)
    have sum : left + 1 + diff = cell r.cur 3 := by dsimp [left]; grind
    have vals := congrArg Fin.val sum
    have small1 : left.val + (1 : F).val < 2013265921 := by
      change left.val + 1 < _; change left.val < _ at posSmall; omega
    have small2 : (left + 1).val + diff.val < 2013265921 := by
      rw [add_small small1]
      change left.val + 1 + diff.val < _
      change left.val < _ at posSmall
      omega
    rw [add_small small2, add_small small1] at vals
    change left.val + 1 + diff.val = _ at vals
    change left.val = _ at pos
    omega
  have bit := z (poly := used *ₑ (k (-1) +ₑ used)) (by
    simp [Site.digitRequirements, Expressions.zeroTest, d, used, columnBit])
  have usedBit : cell r.cur (d + 2) = 0 ∨ cell r.cur (d + 2) = 1 := by
    change cell r.cur (d + 2) * ((-1 : F) + cell r.cur (d + 2)) = 0 at bit
    rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
    · exact .inl off
    · exact .inr (by grind)
  have present (on : cell r.cur (d + 2) = 1) : s.start r + i < (cell r.cur 3).val := by
    apply toLt (total params r (s.before i)) _ before_eq
    exact splitBound used (s.before i) (d+3) (d+4)
      (by simp [Site.digitRequirements, Expressions.zeroTest, d, used]) on
  have absent (off : cell r.cur (d + 2) = 0) : (cell r.cur 3).val ≤ s.start r + i := by
    have gate : total params r pad = 1 := by
      simp [pad, total_minus, live, used, total, h.on, off]
    have bound := splitBound pad (s.after i) (d+5) (d+6)
      (by simp [Site.digitRequirements, Expressions.zeroTest, d, used, pad]) gate
    rw [← pos]
    exact le28 hc bound after_eq
  have natGate := z (poly := (used *ₑ c 10) -ₑ nat) (by
    simp [Site.digitRequirements, Expressions.zeroTest, d, used, nat])
  change cell r.cur (d + 2) * cell r.cur 10 - cell r.cur (d + 9) = 0 at natGate
  have natOff := z (poly := minus (k 1) nat *ₑ c (d + 26)) (by
    simp [Site.digitRequirements, Expressions.zeroTest, d, nat])
  have strOff := z (poly := (minus (k 1) used +ₑ nat) *ₑ c (d + 25)) (by
    simp [Site.digitRequirements, Expressions.zeroTest, d, used, nat])
  simp only [total, total_minus, used, nat] at natOff strOff
  have code := h.kind checked
  constructor
  · intro inRange
    have on := usedBit.resolve_left (by intro off; have := absent off; omega)
    have digitBound := splitBound used (c d) (d+7) (d+8)
      (by simp [Site.digitRequirements, Expressions.zeroTest, d, used]) on
    change (cell r.cur d).val < 2^28 at digitBound
    constructor
    · intro isNat
      have natKind : cell r.cur 2 = 9 := Fin.ext isNat
      have natOn : cell r.cur (d + 9) = 1 := by
        rcases code with ⟨_, natBit, _⟩ | ⟨strKind, _, _⟩
        · rw [on, natBit] at natGate
          grind
        · rw [natKind] at strKind
          exact (by decide : (9 : F) ≠ 10) strKind |>.elim
      have size := splitBound nat (minus (k 16777215) (c d)) (d+10) (d+11)
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, nat]) natOn
      have small := le28 digitBound size (total_minus _ _)
      refine ⟨by change (cell r.cur d).val ≤ 16777215 at small; change (cell r.cur d).val < 16777216; omega, ?_⟩
      intro final
      have beforeZero : total params r (s.before i) = 0 := by
        rw [before_eq]
        have e : total params r (s.position i) + 1 = cell r.cur 3 := by
          apply Fin.ext
          rw [add_small (by change (total params r (s.position i)).val + 1 < _; omega), pos]
          exact final
        grind
      have lastInv := z (poly := nat *ₑ (s.before i *ₑ c (d+21) -ₑ minus (k 1) (c (d+20))))
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, nat, minus])
      have lastProd := z (poly := (nat *ₑ c (d+20)) -ₑ lastGate)
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, nat, lastGate])
      have nonzeroInv := z (poly := lastGate *ₑ (c d *ₑ c (d+24) -ₑ minus (k 1) (c (d+23))))
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, lastGate, minus])
      have nonzeroBit := z (poly := lastGate *ₑ c (d+23))
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, lastGate])
      simp only [total_minus, total, nat, lastGate] at lastInv lastProd nonzeroInv nonzeroBit
      change cell r.cur (d+9) * (total params r (s.before i) * cell r.cur (d+21) -
        (1 - cell r.cur (d+20))) = 0 at lastInv
      rw [beforeZero] at lastInv
      intro off
      rw [off] at nonzeroInv
      grind
    · intro isStr
      have strKind : cell r.cur 2 = 10 := Fin.ext isStr
      have natOff : cell r.cur (d + 9) = 0 := by
        rcases code with ⟨natKind, _, _⟩ | ⟨_, natBit, _⟩
        · rw [strKind] at natKind
          exact (by decide : (10 : F) ≠ 9) natKind |>.elim
        · rw [on, natBit] at natGate
          grind
      have scOn : total params r scalar = 1 := by
        simp [scalar, used, nat, total_minus, total, on, natOff]
      have size := splitBound scalar (minus (k 1114111) (c d)) (d+12) (d+13)
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, used, nat, scalar]) scOn
      have small := le28 digitBound size (total_minus _ _)
      refine ⟨by change (cell r.cur d).val ≤ 1114111 at small; change (cell r.cur d).val < 1114112; omega, ?_⟩
      have highBit := z (poly := high *ₑ (k (-1) +ₑ high))
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, high, columnBit])
      change cell r.cur (d+15) * ((-1 : F) + cell r.cur (d+15)) = 0 at highBit
      rcases (babyBear_mul_eq_zero _ _).mp highBit with low | highOn
      · have gate : total params r (minus scalar high) = 1 := by
          simp [total_minus, scOn, high, total, low]
        have b := splitBound (minus scalar high) (minus (k 55295) (c d)) (d+16) (d+17)
          (by simp [Site.digitRequirements, Expressions.zeroTest, d, used, nat, scalar, high]) gate
        have small := le28 digitBound b (total_minus _ _)
        left
        change (cell r.cur d).val ≤ 55295 at small
        change (cell r.cur d).val < 55296
        omega
      · have on : cell r.cur (d+15) = 1 := by grind
        have b := splitBound high (k (-57344) +ₑ c d) (d+18) (d+19)
          (by simp [Site.digitRequirements, Expressions.zeroTest, d, high]) on
        exact .inr (le28 (left := 57344) (by decide) b (by simp only [total]; grind))
  · intro natural mult
    rcases usedBit with off | on
    · have natZero : cell r.cur (d+9) = 0 := by rw [off] at natGate; grind
      cases natural <;> simp only [Bool.false_eq_true, ite_false, ite_true] at mult <;> grind
    · refine ⟨present on, ?_⟩
      rcases code with ⟨kind, nb, _⟩ | ⟨kind, nb, _⟩ <;>
        cases natural <;> simp only [Bool.false_eq_true, ite_false, ite_true] at mult ⊢ <;> grind

end VLean.K.Literals
