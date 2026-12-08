import Proof.Families.NestedRoseRawSources

/-!
# The toy nested `Lean.Syntax` block over the actual `UserList` prefix

`Lean.Syntax` with the nullary `missing` and the nested `node : UserList Syntax → Syntax`, no universe and no
parameter, after the same preceding `UserList` family as `Rose`. Slots: the former is `4`, `missing` `5`,
`node` `6`, the recursor `7` and the auxiliary recursor of `UserList Syntax` `8`. The stored recursor has the two
motives, then the `missing`, `node`, `nil` and `cons` minors, as the nested generation lays it out.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSyntax
open Core Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose (listName one)

def synName : ConLeche.Name := .str (.str .anonymous "Lean") "Syntax"

def syn : Expr := .const 4 []
def children : Expr := .app (.const 0 [.zero]) syn
def missingVal : Expr := .const 5 []
def nodeHead : Expr := .const 6 []
def nilValue : Expr := .app (.const 1 [.zero]) syn
def consHead : Expr := .app (.const 2 [.zero]) syn

/-- Two motives, then the `missing`, `node`, `nil` and `cons` minors, in de Bruijn syntax. -/
def prefixDomains : List Expr :=
  let motiveLevel := Level.param 0
  [ .pi syn (.sort motiveLevel),
    .pi children (.sort motiveLevel),
    .app (.bvar 1) missingVal,
    .pi children (.pi (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 4) (.app nodeHead (.bvar 1)))),
    .app (.bvar 2) nilValue,
    .pi syn (.pi children (.pi (.app (.bvar 6) (.bvar 1))
      (.pi (.app (.bvar 6) (.bvar 1))
        (.app (.bvar 7) (apps consHead [.bvar 3,.bvar 2]))))) ]

def recType : Expr := prefixDomains.foldr Expr.pi (.pi syn (.app (.bvar 6) (.bvar 0)))
def auxType : Expr := prefixDomains.foldr Expr.pi (.pi children (.app (.bvar 5) (.bvar 0)))

def call (r : Nat) (args : List Expr) (x : Expr) : Expr :=
  .app (apps (.const r [.param 0]) args) x

def missingRhs : Expr := prefixDomains.foldr Expr.lam (.bvar 3)

def nodeRhs : Expr :=
  prefixDomains.foldr Expr.lam (.lam children (apps (.bvar 3)
    [.bvar 0,call 8 [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1] (.bvar 0)]))

def nilRhs : Expr := prefixDomains.foldr Expr.lam (.bvar 1)

def consRhs : Expr :=
  let args : List Expr := [.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  prefixDomains.foldr Expr.lam (.lam syn (.lam children
    (apps (.bvar 2) [.bvar 1,.bvar 0,call 7 args (.bvar 1),call 8 args (.bvar 0)])))

def block : PublicBlock :=
  ⟨⟨0,0,[⟨⟨4,synName,.sort one⟩,0,
    [⟨⟨5,synName.str "missing",syn⟩,0,missingRhs⟩,
     ⟨⟨6,synName.str "node",.pi children syn⟩,1,nodeRhs⟩],
    ⟨7,synName.str "rec",recType⟩,false⟩],true,true⟩,
    [⟨⟨8,synName.str "rec_1",auxType⟩,0,[⟨1,0,nilRhs⟩,⟨2,2,consRhs⟩]⟩]⟩

end VLean.FamilySoundness.NestedSyntax
