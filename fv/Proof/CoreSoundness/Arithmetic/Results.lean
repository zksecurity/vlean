import Proof.CoreSoundness.Arithmetic.Shift

set_option autoImplicit false
namespace VLean.Core.Arithmetic

theorem addition (a b sum : Digits) (i : Nat) (carry : Bool) (row : NatAdd a b sum i carry) :
    decode (a.take i) + decode (b.take i) = decode (sum.take i) + base ^ i * carry.toNat := by
  induction row with
  | nat_add_nil => simp [decode]
  | nat_add_snoc i carry next prior step ih =>
    rw [takeSucc a i, takeSucc b i, takeSucc sum i, Nat.pow_succ]
    have h := congrArg (base ^ i * ·) step
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm next.toNat base] at h ⊢
    omega

private theorem limbProduct {a b v u carry next : Nat} (h : MultiplyLimb a b v u carry next) :
    u + carry + a * b = v + base * next := by
  obtain ⟨al,ah,bl,bh,lo,hi,bridge,_,_,_,_,_,_,_,_,_,rfl,rfl,c,l,rfl⟩ := h
  exact halfProduct _ _ _ _ _ _ _ _ _ _ c l

private theorem innerValue {b u v : Digits} {a i carry : Nat}
    (h : NatProductInner b u v a i carry) :
    decode ((0 :: u).take i) + a * decode (b.take i) = decode (v.take i) + base ^ i * carry := by
  induction h with
  | nat_product_inner_start => simp [decode]
  | nat_product_inner_step j carry next _ _ limb ih =>
    rw [takeSucc (0 :: u) j, takeSucc b j, takeSucc v j, Nat.pow_succ]
    have du : digit (0 :: u) j = (if j = 0 then 0 else digit u (j - 1)) := by
      cases j <;> simp [digit]
    rw [du]
    have := congrArg (base ^ j * ·) (limbProduct limb)
    grind only

private theorem prefixValue {a b v : Digits} {i : Nat} (h : NatProductPrefix a b i v) :
    decode v = decode (a.drop i) * decode b := by
  induction h with
  | nat_product_start v i atEnd empty =>
    simp [List.eq_nil_of_length_eq_zero empty, atEnd, decode]
  | nat_product_step u v i present prior inner ih =>
    have step := innerValue inner
    rw [fullTake _ _ (by simp; omega), fullTake _ _ (by omega), fullTake _ _ (by omega)] at step
    rw [decodeDrop a i]
    simp [decode] at step
    grind only

theorem multiplication (a b v : Digits) (row : NatProduct a b v) :
    decode v = decode a * decode b := by
  cases row with
  | nat_product_small ha hb hv h =>
    simpa [oneDigit _ ha, oneDigit _ hb, oneDigit _ hv] using (limbProduct h).symm
  | nat_product_complete swap f b =>
    cases swap with
    | false => simpa using prefixValue (f rfl)
    | true => simpa [Nat.mul_comm] using prefixValue (b rfl)

private theorem powerIndex {lo hi p q : Nat} {c odd : Bool} (h : PowerStep lo hi p q c odd) :
    lo + base * hi = (p + base * q) + (p + base * q) + odd.toNat := by
  obtain ⟨_,_,_,_,l,r,_⟩ := h
  unfold base at *
  omega

theorem exponentiation (a v : Digits) (lo hi : Nat) (row : NatPower a lo hi v) :
    decode v = decode a ^ (lo + base * hi) := by
  induction row with
  | nat_power_zero v one low => simp [oneDigit _ (Nat.le_of_eq one), low]
  | nat_power_even lo hi p q c u v step prior sq ih =>
    rw [multiplication _ _ _ sq, ih, powerIndex step]
    simp [Nat.pow_add]
  | nat_power_odd lo hi p q c u sq v step prior square product ih =>
    rw [multiplication _ _ _ product, multiplication _ _ _ square, ih, powerIndex step]
    simp [Nat.pow_add]

theorem bitLogic (a b v : Digits) (kind i : Nat) (row : NatLogic a b v kind i) :
    decode (v.take i) = (if kind = 0 then decode a &&& decode b else
      if kind = 1 then decode a ||| decode b else decode a ^^^ decode b) % base ^ i := by
  induction row with
  | nat_logic_nil => simp [decode, Nat.mod_one]
  | nat_logic_step i hk _ hand hor hxor ih =>
    rw [takeSucc, ih, Nat.mod_pow_succ]
    congr 2
    apply digitExt
    intro j hj
    have := bitSums (digit a i) (digit b i)
    rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
    · simp [hand rfl, digitBit _ _ _ hj]
    · have eq : digit v i = digit a i ||| digit b i := by have := hor rfl; omega
      simp [eq, digitBit _ _ _ hj]
    · have eq : digit v i = digit a i ^^^ digit b i := by have := hxor rfl; omega
      simp [eq, digitBit _ _ _ hj]

theorem shift (a v : Digits) (q s i : Nat) (right : Bool) (row : NatShift a v q s right i) :
    decode (v.take i) = (if right then decode a >>> (24 * q + s)
      else decode a <<< (24 * q + s)) % base ^ i := by
  induction row with
  | nat_shift_nil => simp [decode, Nat.mod_one]
  | nat_shift_left i small prior limb ih =>
    rw [takeSucc, ih, Nat.mod_pow_succ]
    exact congrArg (fun x => _ + _ * x) (shiftLeftDigit small limb)
  | nat_shift_right i small prior present limb ih =>
    rw [takeSucc, ih, Nat.mod_pow_succ]
    exact congrArg (fun x => _ + _ * x) (shiftRightDigit small limb)

theorem carryExample : NatAdd [16777215] [1] [0, 1] 2 false :=
  .nat_add_snoc _ _ _ (.nat_add_snoc _ _ true .nat_add_nil rfl) rfl

theorem productExample : NatProduct [3] [5] [15] := by
  apply NatProduct.nat_product_small (by decide) (by decide) (by decide)
  exact ⟨3,0,5,0,0,0,0,by decide⟩

end VLean.Core.Arithmetic
