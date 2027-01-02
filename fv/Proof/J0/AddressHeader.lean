import Proof.J0.Reference.Join

/-! The header of a declaration address. After the kind tag it holds the scope
`vleanaddr` as three big-endian ASCII triples, then one word with the address
version and the Lean release `4.36.0`, one byte each, and last the fields of the
declaration. `vlean_hash::ADDRESS_FIELDS` holds the same four words. -/

set_option autoImplicit false
namespace VLean

/-- `address![tag, a, b, c]` is the header of a declaration address in limbs. -/
syntax:max "address![" term,+ "]" : term
/-- An open header: `address![tag, a | tail]` leaves the limbs after `a` in `tail`. -/
syntax:max "address![" term,+ " | " term "]" : term
/-- The header of a declaration address as a vector. -/
syntax:max "#address![" term,+ "]" : term
/-- The header of a declaration address on a row, with constant scope words. -/
syntax:max "addressExpr![" term,+ "]" : term

macro_rules
  | `(address![$tag, $xs,*]) => `([$tag, 7760997, 6385249, 6579314, 17048576, $xs,*])
  | `(address![$tag, $x | $tail]) =>
    `($tag :: 7760997 :: 6385249 :: 6579314 :: 17048576 :: $x :: $tail)
  | `(#address![$tag, $xs,*]) => `(#v[$tag, 7760997, 6385249, 6579314, 17048576, $xs,*])
  | `(addressExpr![$tag, $xs,*]) =>
    `([$tag, .lit 7760997, .lit 6385249, .lit 6579314, .lit 17048576, $xs,*])

/-- The words decode to the scope and the version. -/
example : [0x766c65, 0x616e61, 0x646472, 0x01042400] = [7760997, 6385249, 6579314, 17048576] := rfl

end VLean
