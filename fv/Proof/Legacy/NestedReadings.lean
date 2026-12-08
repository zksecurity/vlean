/- Historical support for the retired nested rules, retained as proof-side audit data.
This module is not part of the trusted admission rule. -/
/- Additional syntax readings of a public nested block, separate from
   the raw circuit mirror. The public reader counts literal Pi binders
   and scans declared constructor domains without reducing them. These
   checks require no negative judgment or checker-acceptance premise. -/
import Spec.Rules.Families.NestedSources

set_option autoImplicit false
namespace VLean.Core.Families.Nested

def publicMentions (slots : List Nat) : Expr → Bool
  | .const c _ => slots.contains c
  | .fvar _ t => publicMentions slots t
  | .app a b | .lam a b | .pi a b => publicMentions slots a || publicMentions slots b
  | .letE t v b => publicMentions slots t || publicMentions slots v || publicMentions slots b
  | .proj c _ t => slots.contains c || publicMentions slots t
  | _ => false

def publicPiMentions (slots : List Nat) : Expr → Bool
  | .pi a b => publicMentions slots a || publicPiMentions slots b
  | _ => false

def publicRecursive (b : Block) : Bool :=
  b.members.any fun m => m.ctors.any fun c =>
    publicPiMentions (b.members.map (·.former.index)) c.type

structure PublicReadings (p : PublicBlock) : Prop where
  -- added: the literal former telescope supplies the published index count.
  formers : ∀ m ∈ p.original.members, ∃ ds u,
    fieldPiSpine m.former.type = (ds,.sort u) ∧
    ds.length = p.original.numParams + m.numIndices
  -- added: the public recursive flag is read from the declared syntax.
  recursive : p.original.recursive = publicRecursive p.original

end VLean.Core.Families.Nested
