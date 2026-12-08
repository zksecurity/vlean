/-
Fixed public block encoding, stage views and witness data shared by the planned
nested certificates. Constant names are positional slot indices. Declared names
are used separately for freshness and recursor names. Rust still checks a
private mutual block; these definitions do not change admission.
-/
import Spec.Rules.Families.NestedPublicGenerator
import Spec.Rules.Families.NestedPublicSites
import Spec.Rules.Families.Opening

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## Encoding the block -/

def motiveName : ConLeche.Name := .str .anonymous "motive"

/-- A recursor's universe names: the elimination parameter first when large, so raw index 0
is the motive's universe and raw index `i+1` the block's `i`. -/
def recursorFormals (b : Block) : List ConLeche.Name :=
  if b.large then motiveName :: formals b.numUniverses else formals b.numUniverses

def encodeConstant (ps : List ConLeche.Name) (c : Constant) : ConLeche.ConstantVal :=
  ⟨indexNames.constant c.index, ps, encode ps c.type⟩

/-- The encoded block at result sort `s`, as con-leche's reader lays it out. An original
member's recursor targets that member; an auxiliary recursor targets no member. -/
def shape (p : PublicBlock) (s : ConLeche.Level) : ConLeche.BlockShape :=
  let b := p.original
  let ps := formals b.numUniverses
  let rs := recursorFormals b
  { members := b.members.map fun m =>
      { cvT := encodeConstant ps m.former, declared := encodeConstant ps m.former,
        nIdx := m.numIndices,
        ctors := m.ctors.map fun k => (encodeConstant ps k.toConstant, k.numFields) }
    recs := p.recursors.zipIdx.map fun (r, i) =>
      { cvR := encodeConstant rs r.constant, rP := p.recPrefix, mI := p.recPrefix + r.numIndices,
        tgt := min i b.members.length,
        rules := r.rules.map fun row =>
          { ctor := indexNames.constant row.ctor, nfields := row.numFields, fire := .plain,
            rhs := encode rs row.rhs },
        isK := false }
    nP := b.numParams
    elim := if b.large then motiveName else .anonymous
    resSort := s
    large := b.large
    isProp := ConLeche.Level.isEquiv s .zero == some true }

/-! ## Stage views -/

def formerView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView src.environment (formals p.original.numUniverses)
    (p.original.formers.map (·.constant))

def ctorView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView src.environment (formals p.original.numUniverses)
    ((p.original.formers ++ p.original.constructors).map (·.constant))

def ruleView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView (ctorView src p) (recursorFormals p.original) (p.recursors.map (·.constant))

/-! ## Public syntax readings -/

def mentionsAny (slots : List Nat) : Expr → Bool
  | .const c _ => slots.contains c
  | .fvar _ t => mentionsAny slots t
  | .app a b | .lam a b | .pi a b => mentionsAny slots a || mentionsAny slots b
  | .letE t v b => mentionsAny slots t || mentionsAny slots v || mentionsAny slots b
  | .proj c _ t => slots.contains c || mentionsAny slots t
  | _ => false

def piDomainsMention (slots : List Nat) : Expr → Bool
  | .pi a b => mentionsAny slots a || piDomainsMention slots b
  | _ => false

def syntacticRecursive (b : Block) : Bool :=
  b.members.any fun m => m.ctors.any fun c =>
    piDomainsMention (b.members.map (·.former.index)) c.type

/-- The variables the leading parameters have at a major binder after `mi` binders. -/
def leadingParams (np mi : Nat) : List Expr :=
  (List.range np).map fun j => .bvar (mi - 1 - j)

/-! ## The witness -/

structure Witness where
  sort : ConLeche.Level
  params : List ConLeche.Expr
  holes : List ConLeche.Expr
  read : ConLeche.ClassRead
  classes : List ConLeche.TargetMajor
  gen : ConLeche.ClassGen
  tables : List ConLeche.ProjTable

end VLean.Core.Families.Nested.PublicCheck
