/- List terms used by the string-expansion witness. -/
import Spec.Rules.Term

set_option autoImplicit false
namespace VLean.Core.Examples

def charNil : Expr := .app (.const 2 [.zero]) (.const 4 [])

def charCons (ch : Char) (tail : Expr) : Expr :=
  .app (.app (.app (.const 3 [.zero]) (.const 4 []))
    (.app (.const 5 []) (.natLit ch.toNat))) tail

end VLean.Core.Examples
