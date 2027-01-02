import Proof.J0.AddressHeader
import Proof.K.Judgment.Normal.Routing

/-! The constructor-owner provider of production AIR 226, selector 4, register 36.

A request `[ctor, former, ordinal]` on bus 86 is answered by a row that reads both
slot records, with kinds 4 and 5, and opens both addresses. The address of the
former absorbs the header `[54, 0, member, 0, …]` and then the block root. The
address of the constructor absorbs `[54, 1, member, ordinal, …]` and then the same
root. Both slots also carry the same privacy flag. The member index and the
ordinal are range checked in two limbs.

The row is `Rule::ctor_parent` of `crates/vlean-circuit/src/rule.rs`, the member
`ctor-parent` of `group-reduction-helpers` in `groups.rs`. In the candidate key it
occupies the interactions 22 to 36 of AIR 226, and its own polynomials are the last
four of that AIR. No other AIR of the key provides bus 86. -/

set_option autoImplicit false
namespace VLean.K.Slot.CtorPositions
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record checkBus)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The compression of a package address header from the zero state. -/
def headerStep (role member ordinal : Swirl.Expr) (state : Nat) : Interaction :=
  need 4 2 (List.replicate 8 (k 0) ++ addressExpr![k 54, role, member, ordinal] ++
    (List.range' state 8).map c)

/-- The compression of the block root at columns 59 to 66 after a header. The
request carries the difference of the two states. -/
def rootStep (state out : Nat) : Interaction :=
  need 4 2 ((List.range' state 8).map c ++ (List.range' 59 8).map c ++
    (List.range 8).map fun i => (c (state + i) *ₑ k (-1)) +ₑ c (out + i))

/-- The address lookup of the slot at column `slot`. -/
def addressRead (slot digest : Nat) : Interaction :=
  need 4 28 (c slot :: (List.range' digest 8).map c)

/-- `ctor-parent`: the former slot at column 5, the constructor slot at column 35, the
member index at column 29 and the ordinal at column 32. -/
def ctorOwner : Member where
  air := 226
  selector := 4
  mult := 104
  bus := 86
  message := [c 35, c 5, c 32]
  zeros := [eq 4 6 (k 4), eq 4 36 (k 5)]
  reads := [record 4 7 5 24, record 4 7 35 24, need 4 127 [c 5, c 67], need 4 127 [c 35, c 67],
    headerStep (k 0) (c 29) (k 0) 68, rootStep 68 76, addressRead 5 76,
    headerStep (k 1) (c 29) (c 32) 84, rootStep 84 92, addressRead 35 92]
  splits := [natural 4 29, natural 4 32]

/-- Every interaction on bus 86 is a request with a bit count or the provider of
`ctorOwner` in AIR 226, and that AIR has the polynomials, requests and range checks
of `ctorOwner`. -/
def checkInventory (key : OracleCircuit) : Bool := checkBus key 86 [ctorOwner]

end VLean.K.Slot.CtorPositions
