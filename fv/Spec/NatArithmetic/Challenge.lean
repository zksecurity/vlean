/-
Five arithmetic theorems describe the little-endian limbs consumed by natural reductions.
Addition tracks the carry; multiplication and exponentiation recover the decoded result.
bitLogic and shift compute modulo base^i, enough at the result width checked by the
reduction rows (left shifts allow a carry and right shifts discard q input limbs).
carryExample and productExample are individual derivations.
Rust: literal.rs and rule/{natural,product,power,shift}.rs, linked by inspection.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
-/
import Spec.Rules.NatArithmetic

set_option autoImplicit false
namespace VLean.Core.Arithmetic

theorem addition (a b sum : Digits) (i : Nat) (carry : Bool) (row : NatAdd a b sum i carry) :
    decode (a.take i) + decode (b.take i) = decode (sum.take i) + base ^ i * carry.toNat := by sorry

theorem multiplication (a b v : Digits) (row : NatProduct a b v) :
    decode v = decode a * decode b := by sorry

theorem exponentiation (a v : Digits) (lo hi : Nat) (row : NatPower a lo hi v) :
    decode v = decode a ^ (lo + base * hi) := by sorry

theorem bitLogic (a b v : Digits) (kind i : Nat) (row : NatLogic a b v kind i) :
    decode (v.take i) = (if kind = 0 then decode a &&& decode b else
      if kind = 1 then decode a ||| decode b else decode a ^^^ decode b) % base ^ i := by sorry

theorem shift (a v : Digits) (q s i : Nat) (right : Bool) (row : NatShift a v q s right i) :
    decode (v.take i) = (if right then decode a >>> (24 * q + s)
      else decode a <<< (24 * q + s)) % base ^ i := by sorry

theorem carryExample : NatAdd [16777215] [1] [0, 1] 2 false := by sorry

theorem productExample : NatProduct [3] [5] [15] := by sorry

end VLean.Core.Arithmetic
