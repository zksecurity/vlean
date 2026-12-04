/-
The base-2^24 prefix and carry in NatAdd certify ordinary addition. NatProduct
certifies multiplication, including its half-limb split, inner accumulation and
prefix rows. NatPower certifies exponentiation with a two-word exponent. NatLogic
and NatShift certify the low limbs of the requested bit operation. Each claim uses
little-endian decoded natural numbers. bitLogic and shift compute modulo base^i.
The logic rows cover both operands and the result. The shifts cover the entire
result width (including carry on left shifts and dropping q limbs on right shifts). The literal parsing and arithmetic AIR in
crates/vlean-circuit/src/literal.rs and rule/{natural,product,power,shift}.rs are
linked by inspection only. These helper judgments do not type or reduce Lean terms.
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
