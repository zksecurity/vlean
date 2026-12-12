/-
Pinned string constants and the nil and cons rows for expansion to a list of characters.
Rust: rule/string.rs Rule::string_constant and Rule::string_rule; literal.rs literal_hash
and literal_chunk for the scalar sequence.
Inspected at commit 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.
Assume validated string rows. String.toList follows scalar order. Character zero
uses zero natural limbs; every other scalar fits in a single limb. Distinct identifiers
can denote the same payload.
Spec.Rules.JudgmentRules contains string expansion, equality and both literal typing rows. Soundness
covers both StringList rows here.
-/
import Spec.Rules.Environment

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

-- A provider proves that this member of the literal package is available at the row's cutoff.
def NatCtorSlot (s : Environment) (succ : Bool) : Prop :=
  ∃ c p t, s.natCtorAddress c = some succ ∧ s.constType c 0 t p

def NatSlots (s : Environment) : Prop := NatCtorSlot s false ∧ NatCtorSlot s true

def StringSlot (s : Environment) (pin : StringPin) (arity : Nat) : Prop :=
  ∃ c p, stringConstant s c pin arity p

def StringSlots (s : Environment) : Prop :=
  NatSlots s ∧ StringSlot s .ofList 0 ∧ StringSlot s .listNil 1 ∧
    StringSlot s .listCons 1 ∧ StringSlot s .charOfNat 0

end VLean.Core
