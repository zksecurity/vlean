/-
Finite source views for the planned public nested-admission rule. Rust has
not implemented this replacement. These are data reconstructed from public
slot indices, stored types and positive facts of the preceding context.
They are not an environment obtained by running another checker.

Positional names below encode slot indices. Declared names and the proof's
internal name assignment do not affect this encoding. The source group
membership is authenticated by the surrounding admission history.
-/
import Spec.Rules.Families.NestedLiteral
import Spec.CoreSoundness.Translation
import ConLeche.Kernel.Env

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness

def indexNames : Names := ⟨ConLeche.Name.num .anonymous, ConLeche.Name.num .anonymous⟩

def formals (arity : Nat) : List ConLeche.Name :=
  (List.range arity).map (ConLeche.Name.num .anonymous)

def encode (ps : List ConLeche.Name) (e : Expr) : ConLeche.Expr :=
  term (declarationNames indexNames ps) id e

inductive SourceEntry where
  | typeOnly (index arity : Nat) (type : Expr)
  | former (group : SourceGroup) (member : SourceMember)
  | ctor (group : SourceGroup) (member : SourceMember) (constructor : Constant)
      (position numFields : Nat)
  | alias (index target : Nat) (sort : Level)
  | definition (index arity : Nat) (type body : Expr)

def SourceEntry.index : SourceEntry → Nat
  | .typeOnly i _ _ | .alias i _ _ | .definition i _ _ _ => i
  | .former _ m => m.former.index
  | .ctor _ _ c _ _ => c.index

def SourceEntry.arity : SourceEntry → Nat
  | .typeOnly _ u _ => u
  | .former g _ | .ctor g _ _ _ _ => g.numUniverses
  | .alias _ _ _ => 0
  | .definition _ u _ _ => u

def SourceEntry.type : SourceEntry → Expr
  | .typeOnly _ _ t => t
  | .former _ m => m.former.type
  | .ctor _ _ c _ _ => c.type
  | .alias _ _ u => .sort u
  | .definition _ _ type _ => type

def SourceEntry.value (e : SourceEntry) : ConLeche.ConstantVal :=
  ⟨indexNames.constant e.index,formals e.arity,encode (formals e.arity) e.type⟩

def SourceEntry.record (e : SourceEntry) : ConLeche.ConstantInfo :=
  match e with
  | .typeOnly _ _ _ => .thmInfo e.value
  | .former g m => .indInfo e.value
      { all := g.members.map (fun x => indexNames.constant x.former.index),
        nparams := g.numParams, nIdx := m.numIndices,
        ctors := m.ctors.map (fun x => indexNames.constant x.index) }
  | .ctor g m _ _ nf => .ctorInfo e.value g.numParams nf (indexNames.constant m.former.index)
  | .alias _ target _ => .defnInfo e.value (.const (indexNames.constant target) []) .abbrev
  | .definition _ arity _ body => .defnInfo e.value (encode (formals arity) body) .abbrev

def SourceEntry.valid (before : Context) (groups : List SourceGroup) (e : SourceEntry) : Prop :=
  (∃ q, before.1.constType e.index e.arity e.type q) ∧ Syntax e.arity e.type ∧
    match e with
    | .typeOnly _ _ _ => True
    | .former g m => g ∈ groups ∧ m ∈ g.members ∧
        before.2.indData m.former.index g.numParams m.numIndices m.ctors.length g.recursive.toNat
    | .ctor g m c j nf => g ∈ groups ∧ m ∈ g.members ∧ m.ctors[j]? = some c ∧
        before.2.ctorOf c.index m.former.index j ∧ ∃ q, before.2.ctorData c.index g.numParams nf q
    | .alias i target _ => before.1.kind i = .definition ∧ before.1.natOpClass i = 0 ∧
        before.1.eliminator i = false ∧
        ∃ q, before.1.constType i 0 e.type q ∧ before.1.constValue i (.const target []) q
    | .definition i arity type body => Syntax arity body ∧
        before.1.kind i = .definition ∧ before.1.natOpClass i = 0 ∧
        before.1.eliminator i = false ∧
        ∃ q, before.1.constType i arity type q ∧ before.1.constValue i body q

structure Sources (before : Context) (groups : List SourceGroup) where
  entries : List SourceEntry
  distinct : (entries.map SourceEntry.index).Nodup
  valid : ∀ e ∈ entries, e.valid before groups
  complete : ∀ e ∈ entries, ∀ g m, e = .former g m → ∀ j c,
    m.ctors[j]? = some c → ∃ nf, SourceEntry.ctor g m c j nf ∈ entries

def Sources.environment {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) : ConLeche.Env :=
  ⟨source.entries.map SourceEntry.record,[]⟩

end VLean.Core.Families.Nested.PublicCheck
