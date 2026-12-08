/- Historical transcription of the Rust private nested pipeline. This
module is proof-side audit material and is not an admission rule or a
trusted challenge definition. -/
/- The additional nested class check, separate from the inspected raw rule.
   The rows compared are those of the same copied constructor, in all
   copies of its source former. No negative definitional-equality
   judgment and no checker acceptance or semantic premise is used. -/
import Proof.Legacy.Nested

set_option autoImplicit false
namespace VLean.Core.Families.Nested

inductive RestoredFieldShape where
  | ordinary
  | recursive (telescope : List Expr) (former : Nat) (indices : List Expr)

def eraseFieldAnnotations : Expr → Expr
  | .fvar i _ => .fvar i (.sort .zero)
  | .app f a => .app (eraseFieldAnnotations f) (eraseFieldAnnotations a)
  | .pi A B => .pi (eraseFieldAnnotations A) (eraseFieldAnnotations B)
  | .lam A B => .lam (eraseFieldAnnotations A) (eraseFieldAnnotations B)
  | .letE A v b => .letE (eraseFieldAnnotations A) (eraseFieldAnnotations v) (eraseFieldAnnotations b)
  | .proj i j e => .proj i j (eraseFieldAnnotations e)
  | e => e

/-- The parameter count of a restored former, not the parameter count of its
private copy. The old container's parameter count is read at its source. -/
def PublicParameterCount (c : Compiler) (p : PublicBlock) (former np : Nat) : Prop :=
  (∃ m ∈ p.original.members, m.former.index = former ∧ np = p.original.numParams) ∨
  (∃ g ∈ c.sources, ∃ m ∈ g.members, m.former.index = former ∧ np = g.numParams)

def ReadsRestoredField (c : Compiler) (p : PublicBlock) (r : Restoration) (params recursiveFields : List Expr)
    (field walked : Expr) : RestoredFieldShape → Prop
  | .ordinary => field ∉ recursiveFields
  | .recursive ds former indices =>
    field ∈ recursiveFields ∧ ∃ e tele leaf levels args np,
      Restore r params walked e ∧ fieldPiSpine e = (tele,leaf) ∧ Spine leaf (.const former levels) args ∧
      PublicParameterCount c p former np ∧ np ≤ args.length ∧
      ds = tele.map eraseFieldAnnotations ∧ indices = (args.drop np).map eraseFieldAnnotations

/-- The field mask, recursive telescopes and recursive terminal indices read
off a constructor's private opening after restoration. At the same former
the number of terminal arguments is fixed by the parameter and index counts. -/
def ReadsRestoredFields (c : Compiler) (p : PublicBlock) (shadow : Block) (aux : List Auxiliary)
    (layout : MutualLayout) (ctor : MutualConstructorLayout) (shapes : List RestoredFieldShape) : Prop :=
  ctor.fields.length = ctor.walked.length ∧ ctor.fields.length = shapes.length ∧
  ∀ (i : Nat) field walked shape, ctor.fields[i]? = some field →
    ctor.walked[i]? = some walked → shapes[i]? = some shape →
    ReadsRestoredField c p (restoration c p shadow aux) layout.params ctor.recursiveFields field walked shape

/-- Read the same copied constructor from the same recipe without universe
simplification. The public walk substitutes levels literally. -/
def LiteralCopy (c : Compiler) (a : Auxiliary) (k : Nat) : Prop :=
  ∃ old raw levels args params shifted tail body, a.source.ctors[k]? = some old ∧
    a.rawCtors[k]? = some raw ∧ params.length = c.publicBlock.numParams ∧ LocalsAfter params 0 ∧
    CloseLam Abs (apps (.const a.source.former.index levels) args) params a.recipe ∧
    LInst old.type levels shifted ∧ PiTail shifted args.length tail ∧
    Inst tail args.reverse 0 body ∧ ClosePi Abs body params raw

/-- Each copy of one source former must give the same reading of each of
its constructors. This intentionally compares distinct keys even when
they will not be grouped into the same public class. -/
def AllCopiedFieldsAgree (c : Compiler) (p : PublicBlock) (shadow : Block)
    (layout : MutualLayout) (aux : List Auxiliary) : Prop :=
  ∀ (i j k : Nat) a b, i < j → aux[i]? = some a → aux[j]? = some b →
    a.source.former.index = b.source.former.index → k < a.source.ctors.length →
    ∃ ma mb ca cb shapes,
      layout.members[p.original.members.length+i]? = some ma ∧
      layout.members[p.original.members.length+j]? = some mb ∧
      ma.ctors[k]? = some ca ∧ mb.ctors[k]? = some cb ∧
      -- added: the positional comparison must not depend on fresh depths.
      ca.fields.map eraseFieldAnnotations = cb.fields.map eraseFieldAnnotations ∧
      -- added: compared fields already have their walked syntax. This
      -- excludes simplification during delta, beta or let reduction.
      ca.walked = ca.domains ∧ cb.walked = cb.domains ∧
      -- added: the copies compared here also read without level simplification.
      LiteralCopy c a k ∧ LiteralCopy c b k ∧
      ReadsRestoredFields c p shadow aux layout ca shapes ∧
      ReadsRestoredFields c p shadow aux layout cb shapes

end VLean.Core.Families.Nested
