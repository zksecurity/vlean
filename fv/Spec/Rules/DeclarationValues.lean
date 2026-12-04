/-
The slot's address is its declaration value, shared wherever the declaration
is referenced. Point addresses contain the kind, name, universe count and
the payload selected in rule.rs::declaration. Family members are addressed
by their block and coordinates (rule/inductive.rs::publish_inductive_member).
A recursor’s name and universe count are checked at its publication.
The quotient address selects a role in the fixed package (rule/quotient.rs).
-/
import Spec.Rules.QuotientValues

set_option autoImplicit false
namespace VLean.AdmissionRules
open VLean.AdmissionSoundness.QuotientPackage

inductive MemberRole where
  | former | ctor | recursor

def MemberRole.index : MemberRole → Cell | .former => 0 | .ctor => 1 | .recursor => 2

inductive Declaration where
  | axiomDecl (name : ConLeche.Name) (universes : Cell) (type : Value)
  | definition (name : ConLeche.Name) (universes : Cell) (type body : Value)
  | theoremDecl (name : ConLeche.Name) (universes : Cell) (type : Value)
  | opaqueDecl (name : ConLeche.Name) (universes : Cell) (type body : Value)
  | member (block : FamilyBlock) (interfaces : Option Value) (role : MemberRole)
      (i j : Cell) (recursorName : ConLeche.Name) (recursorUniverses : Cell)
  | quotient (part : Part)

def Declaration.kind : Declaration → Cell
  | .axiomDecl .. => 0 | .definition .. => 1 | .theoremDecl .. => 2 | .opaqueDecl .. => 3
  | .member _ _ role .. => 4 + role.index | .quotient k => VLean.AdmissionSoundness.QuotientPackage.kind k

def Declaration.name : Declaration → ConLeche.Name
  | .axiomDecl n .. | .definition n .. | .theoremDecl n .. | .opaqueDecl n .. => n
  | .member b _ .former i _ _ _ => ((b.members[i.val]?).map FamilySpec.name).getD .anonymous
  | .member b _ .ctor i j _ _ =>
      ((b.members[i.val]?).bind (fun f => (f.constructors[j.val]?).map Prod.fst)).getD .anonymous
  | .member _ _ .recursor _ _ n _ => n
  | .quotient k => memberName k

def Declaration.universes : Declaration → Cell
  | .axiomDecl _ u .. | .definition _ u .. | .theoremDecl _ u .. | .opaqueDecl _ u .. => u
  | .member b _ .former .. | .member b _ .ctor .. => b.universes
  | .member _ _ .recursor _ _ _ u => u
  | .quotient k => arity k

def Declaration.isPrivate : Declaration → Bool
  | .member _ interfaces .. => interfaces.isNone
  | _ => false

def Declaration.address : Declaration → Value
  | .axiomDecl n u t => Value.record .addrAxiom [u] [.name n,t]
  | .definition n u t v => Value.record .addrDef [u] [.name n,t,v]
  | .theoremDecl n u t => Value.record .addrThm [u] [.name n,t]
  | .opaqueDecl n u t v => Value.record .addrOpaque [u] [.name n,t,v]
  | .member b interfaces role i j _ _ =>
      let root := match interfaces with
        | none => b.value | some interface => Value.record .blockInterface [] [b.value,interface]
      Value.record .addrMember [role.index,i,j] [root]
  | .quotient k => memberAddress k

end VLean.AdmissionRules
