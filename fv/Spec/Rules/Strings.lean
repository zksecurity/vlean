/-
Pinned string constants and the nil and cons rows for expansion to a list of characters.
Rust: rule/string.rs Rule::string_constant and Rule::string_rule; literal.rs literal_hash
and literal_chunk for the scalar sequence.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated string rows. String.toList follows scalar order. Character zero
uses zero natural limbs; every other scalar fits in a single limb. Distinct identifiers
can denote the same payload.
Typing contains string expansion, equality and both literal typing rows. Soundness
covers both StringList rows here.
-/
import Spec.Rules.Reduction

set_option autoImplicit false
namespace VLean.Core

-- string_constant checks the address and consumes ConstType with the slot's own type.
def stringConstant (env : Environment) (c : Nat) (pin : StringPin) (arity provider : Nat) : Prop :=
  env.stringAddress c = some pin ∧ env.constType c arity (env.slotType c) provider

inductive StringList (env : Environment) (s : String) : Nat → Expr → Prop where
  -- rule/string.rs Rule::string_rule("list-nil"), string_constant
  | string_list_nil (i nilSlot charSlot pNil pChar : Nat) (endIndex : i = s.toList.length)
      (nilDecl : stringConstant env nilSlot .listNil 1 pNil)
      (charDecl : stringConstant env charSlot .charType 0 pChar) :
      StringList env s i (.app (.const nilSlot [.zero]) (.const charSlot []))
  -- rule/string.rs Rule::string_rule("list-cons"), string_constant
  | string_list_cons (i consSlot charSlot ofNat pCons pChar pOfNat : Nat) (tail : Expr) (ch : Char)
      (rest : StringList env s (i + 1) tail) (cons : stringConstant env consSlot .listCons 1 pCons)
      (charDecl : stringConstant env charSlot .charType 0 pChar)
      (ofNatDecl : stringConstant env ofNat .charOfNat 0 pOfNat)
      (scalar : s.toList[i]? = some ch) : StringList env s i
      (.app (.app (.app (.const consSlot [.zero]) (.const charSlot []))
        (.app (.const ofNat []) (.natLit ch.toNat))) tail)

end VLean.Core
