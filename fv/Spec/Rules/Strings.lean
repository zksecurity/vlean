/-
String list expansion, inspected in crates/vlean-circuit/src/rule/string.rs at 389aed5b.
String.toList is the Unicode scalar sequence authenticated by literal.rs. The NAT
argument to Char.ofNat has count zero for scalar zero, and otherwise one digit
equal to the scalar. Its decoded value is therefore precisely ch.toNat. Distinct
identifiers may denote the same payload. This link is by inspection only.
-/
import Spec.Rules.Reduction

set_option autoImplicit false
namespace VLean.Core

-- string_constant checks the address and consumes ConstType with the slot's own type.
def stringConstant (env : Environment) (c : Nat) (pin : StringPin) (arity provider : Nat) : Prop :=
  env.stringAddress c = some pin ∧ env.constType c arity (env.slotType c) provider

inductive StringList (env : Environment) (s : String) : Nat → Expr → Prop where
  -- rule/string.rs string_rule("list-nil"), string_constant
  | string_list_nil (i nilSlot charSlot pNil pChar : Nat) (endIndex : i = s.toList.length)
      (nilDecl : stringConstant env nilSlot .listNil 1 pNil)
      (charDecl : stringConstant env charSlot .charType 0 pChar) :
      StringList env s i (.app (.const nilSlot [.zero]) (.const charSlot []))
  -- rule/string.rs string_rule("list-cons"), string_constant
  | string_list_cons (i consSlot charSlot ofNat pCons pChar pOfNat : Nat) (tail : Expr) (ch : Char)
      (rest : StringList env s (i + 1) tail) (cons : stringConstant env consSlot .listCons 1 pCons)
      (charDecl : stringConstant env charSlot .charType 0 pChar)
      (ofNatDecl : stringConstant env ofNat .charOfNat 0 pOfNat)
      (scalar : s.toList[i]? = some ch) : StringList env s i
      (.app (.app (.app (.const consSlot [.zero]) (.const charSlot []))
        (.app (.const ofNat []) (.natLit ch.toNat))) tail)

end VLean.Core
