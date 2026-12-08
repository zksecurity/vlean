import Proof.Families.NestedRoseBase

/-!
# The doubly nested `Layers` block over the actual `UserList` prefix

`inductive Layers | node : UserList (UserList Layers) → Layers`, no universe and no parameter, after the admitted
`UserList` family. Slots: former `4`, constructor `5`, recursor `6`, and the auxiliary recursors of
`UserList (UserList Layers)` `7` and of `UserList Layers` `8`. The stored recursor has three motives, then the
`node`, `nil`, `cons` (at `UserList (UserList Layers)`), `nil`, `cons` (at `UserList Layers`) minors.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLayers
open Core Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose (listName one)

def layersName : ConLeche.Name := .str .anonymous "Layers"

def layers : Expr := .const 4 []
def inner : Expr := .app (.const 0 [.zero]) layers
def outer : Expr := .app (.const 0 [.zero]) inner
def nodeHead : Expr := .const 5 []
def nilInner : Expr := .app (.const 1 [.zero]) inner
def consInner : Expr := .app (.const 2 [.zero]) inner
def nilLayers : Expr := .app (.const 1 [.zero]) layers
def consLayers : Expr := .app (.const 2 [.zero]) layers

/-- Three motives, then the `node`, outer `nil`, outer `cons`, inner `nil` and inner `cons` minors, in de Bruijn
syntax. -/
def prefixDomains : List Expr :=
  let motiveLevel := Level.param 0
  [ .pi layers (.sort motiveLevel),
    .pi outer (.sort motiveLevel),
    .pi inner (.sort motiveLevel),
    .pi outer (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app nodeHead (.bvar 1)))),
    .app (.bvar 2) nilInner,
    .pi inner (.pi outer (.pi (.app (.bvar 4) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1))
      (.app (.bvar 7) (apps consInner [.bvar 3, .bvar 2]))))),
    .app (.bvar 3) nilLayers,
    .pi layers (.pi inner (.pi (.app (.bvar 8) (.bvar 1)) (.pi (.app (.bvar 7) (.bvar 1))
      (.app (.bvar 8) (apps consLayers [.bvar 3, .bvar 2]))))) ]

def recType : Expr := prefixDomains.foldr Expr.pi (.pi layers (.app (.bvar 8) (.bvar 0)))
def auxType1 : Expr := prefixDomains.foldr Expr.pi (.pi outer (.app (.bvar 7) (.bvar 0)))
def auxType2 : Expr := prefixDomains.foldr Expr.pi (.pi inner (.app (.bvar 6) (.bvar 0)))

def call (r : Nat) (args : List Expr) (x : Expr) : Expr :=
  .app (apps (.const r [.param 0]) args) x

/-- The `node` minor gets the recursive call on its list of lists. -/
def nodeRhs : Expr :=
  prefixDomains.foldr Expr.lam (.lam outer (apps (.bvar 5)
    [.bvar 0, call 7 [.bvar 8,.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1] (.bvar 0)]))

def nilOuterRhs : Expr := prefixDomains.foldr Expr.lam (.bvar 3)

/-- The outer `cons` minor gets a call at the inner list and one at the outer list. -/
def consOuterRhs : Expr :=
  let args : List Expr := [.bvar 9,.bvar 8,.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  prefixDomains.foldr Expr.lam (.lam inner (.lam outer
    (apps (.bvar 4) [.bvar 1,.bvar 0,call 8 args (.bvar 1),call 7 args (.bvar 0)])))

def nilInnerRhs : Expr := prefixDomains.foldr Expr.lam (.bvar 1)

/-- The inner `cons` minor gets a `Layers` call and one at the inner list. -/
def consInnerRhs : Expr :=
  let args : List Expr := [.bvar 9,.bvar 8,.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  prefixDomains.foldr Expr.lam (.lam layers (.lam inner
    (apps (.bvar 2) [.bvar 1,.bvar 0,call 6 args (.bvar 1),call 8 args (.bvar 0)])))

def block : PublicBlock :=
  ⟨⟨0,0,[⟨⟨4,layersName,.sort one⟩,0,
    [⟨⟨5,layersName.str "node",.pi outer layers⟩,1,nodeRhs⟩],
    ⟨6,layersName.str "rec",recType⟩,false⟩],true,true⟩,
    [⟨⟨7,layersName.str "rec_1",auxType1⟩,0,[⟨1,0,nilOuterRhs⟩,⟨2,2,consOuterRhs⟩]⟩,
     ⟨⟨8,layersName.str "rec_2",auxType2⟩,0,[⟨1,0,nilInnerRhs⟩,⟨2,2,consInnerRhs⟩]⟩]⟩

end VLean.FamilySoundness.NestedLayers
