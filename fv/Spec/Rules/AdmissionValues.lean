/-
Admission compares the values committed to by the circuit. A name is a
hierarchical name. A constant occurrence in an exported term carries the
declaration address, so renumbering the local store preserves that term.
Block specifications, member interfaces and their ordered prefixes retain
their tags, scalar fields and children (vlean-hash/src/lib.rs at c192d6dd).
-/
import Spec.Rules.Term
import ConLeche.Kernel.Name

set_option autoImplicit false

namespace VLean.AdmissionRules

abbrev Cell := Fin 2013265921

inductive RecordTag where
  | addrAxiom | addrBlock | addrDef | addrMember | addrOpaque | addrThm
  | memberReference | memberInterface | blockInterface | core | indSpec | infoAxiom | infoCtor | infoDef | infoInd
  | infoOpaque | infoRec | infoThm | memberInterfaces | recRule | axiomSet
  | quotientPackage | quotientMember | quotientInfo
  deriving DecidableEq

deriving instance DecidableEq for Level
deriving instance DecidableEq for Expr

inductive Value where
  | name (value : ConLeche.Name)
  | leaf (value : Expr)
  | fvar (depth : Nat) (type : Value)
  | constant (address : Value) (levels : List Level)
  | self (member : Nat) (levels : List Level)
  | app (fn arg : Value)
  | lam (dom body : Value)
  | pi (dom body : Value)
  | letE (type val body : Value)
  | proj (owner : Value) (field : Nat) (target : Value)
  | start (tag : RecordTag) (scalars : List Cell)
  | snoc (previous entry : Value)
  deriving DecidableEq

def Value.record (tag : RecordTag) (scalars : List Cell) (fields : List Value) : Value :=
  fields.foldl Value.snoc (.start tag scalars)

def Value.ofTerm (address : Nat → Value) : Expr → Value
  | .const c us => .constant (address c) us
  | .fvar k a => .fvar k (ofTerm address a)
  | .app f x => .app (ofTerm address f) (ofTerm address x)
  | .lam a b => .lam (ofTerm address a) (ofTerm address b)
  | .pi a b => .pi (ofTerm address a) (ofTerm address b)
  | .letE t v b => .letE (ofTerm address t) (ofTerm address v) (ofTerm address b)
  | .proj c i a => .proj (address c) i (ofTerm address a)
  | e => .leaf e

def Value.axioms (addresses : List Value) : Value :=
  Value.record .axiomSet [Fin.ofNat _ addresses.length] addresses

-- vlean-hash/src/lib.rs IndSpec and block_address_from_specs.
structure FamilySpec where
  name : ConLeche.Name
  type : Value
  constructors : List (ConLeche.Name × Value)
  deriving DecidableEq

def FamilySpec.value (f : FamilySpec) : Value :=
  Value.record .indSpec [Fin.ofNat _ f.constructors.length]
    ([.name f.name,f.type] ++ f.constructors.flatMap (fun (n,t) => [.name n,t]))

structure FamilyBlock where
  universes : Cell
  parameters : Cell
  members : List FamilySpec
  deriving DecidableEq

def FamilyBlock.value (b : FamilyBlock) : Value :=
  Value.record .addrBlock [b.universes,b.parameters,Fin.ofNat _ b.members.length] (b.members.map FamilySpec.value)

end VLean.AdmissionRules
