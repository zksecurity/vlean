import Spec.TermAdmission.Admitted
import Proof.Families.NestedRoseBase

/-!
# Blocks whose container is hidden from literal discovery

Each block is the public `Rose` block (`NestedRose.block`) over the admitted `UserList` family, with the
node's field written so that the container `UserList T` is not its literal head: behind a beta redex,
behind a `let` whose body uses its variable, or behind a definition `Alias := fun X => UserList X`. The
Lean kernel rejects all three (its nested discovery reads the field without reduction); the recursor
records are `Rose`'s, over the field as written, at the block's own slots.

Slots: `T` at `t`, `T.mk` at `t+1`, `T.rec` at `t+2`, `T.rec_1` at `t+3`; `UserList` at 0, `nil` at 1,
`cons` at 2.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission

def tName : ConLeche.Name := .str .anonymous "T"
def aliasName : ConLeche.Name := .str .anonymous "Alias"
def one : Level := .succ .zero

/-- `UserList.{0} x`. -/
def listOf (x : Expr) : Expr := .app (.const 0 [.zero]) x

section Hidden
variable (t : Nat) (field : Expr)

def tee : Expr := .const t []
def children : Expr := listOf (tee t)
def mkHead : Expr := .const (t+1) []
def nilValue : Expr := .app (.const 1 [.zero]) (tee t)
def consHead : Expr := .app (.const 2 [.zero]) (tee t)

/-- Two motives, then the `mk` minor over the field as written, the `nil` and `cons` minors. -/
def prefixDomains : List Expr :=
  let motiveLevel := Level.param 0
  [ .pi (tee t) (.sort motiveLevel),
    .pi (children t) (.sort motiveLevel),
    .pi field (.pi (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 3) (.app (mkHead t) (.bvar 1)))),
    .app (.bvar 1) (nilValue t),
    .pi (tee t) (.pi (children t) (.pi (.app (.bvar 5) (.bvar 1))
      (.pi (.app (.bvar 5) (.bvar 1))
        (.app (.bvar 6) (apps (consHead t) [.bvar 3,.bvar 2]))))) ]

def recType : Expr := (prefixDomains t field).foldr Expr.pi (.pi (tee t) (.app (.bvar 5) (.bvar 0)))
def auxType : Expr :=
  (prefixDomains t field).foldr Expr.pi (.pi (children t) (.app (.bvar 4) (.bvar 0)))

def call (r : Nat) (args : List Expr) (x : Expr) : Expr :=
  .app (apps (.const r [.param 0]) args) x

def mkRhs : Expr :=
  (prefixDomains t field).foldr Expr.lam (.lam field (apps (.bvar 3)
    [.bvar 0,call (t+3) [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1] (.bvar 0)]))

def nilRhs : Expr := (prefixDomains t field).foldr Expr.lam (.bvar 1)

def consRhs : Expr :=
  let args : List Expr := [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  (prefixDomains t field).foldr Expr.lam (.lam (tee t) (.lam (children t)
    (apps (.bvar 2) [.bvar 1,.bvar 0,call (t+2) args (.bvar 1),call (t+3) args (.bvar 0)])))

/-- `inductive T | mk : field → T` with `Rose`'s recursors, at slots `t ..< t+4`. -/
def hiddenBlock : PublicBlock :=
  ⟨⟨0,0,[⟨⟨t,tName,.sort one⟩,0,
    [⟨⟨t+1,tName.str "mk",.pi field (tee t)⟩,1,mkRhs t field⟩],
    ⟨t+2,tName.str "rec",recType t field⟩,false⟩],true,true⟩,
    [⟨⟨t+3,tName.str "rec_1",auxType t field⟩,0,[⟨1,0,nilRhs t field⟩,⟨2,2,consRhs t field⟩]⟩]⟩

end Hidden

/-- `(fun X => UserList X) T`: the container behind a beta redex. -/
def betaField : Expr := .app (.lam (.sort one) (listOf (.bvar 0))) (tee 4)
/-- `let X := T; UserList X`: a `let` whose body uses its variable. -/
def letField : Expr := .letE (.sort one) (tee 4) (listOf (.bvar 0))
/-- `Alias T`, `Alias` the definition at slot 4. -/
def deltaField : Expr := .app (.const 4 []) (tee 5)

def betaBlock : PublicBlock := hiddenBlock 4 betaField
def letBlock : PublicBlock := hiddenBlock 4 letField
def deltaBlock : PublicBlock := hiddenBlock 5 deltaField

/-- `def Alias : Type → Type := fun X => UserList X`, at slot 4 after `UserList`. -/
def aliasPoint : Point :=
  ⟨4,aliasName,0,.pi (.sort one) (.sort one),.definition (.lam (.sort one) (listOf (.bvar 0)))⟩

abbrev listPrior : List Declaration := [.family NestedRose.listBlock]
abbrev aliasPrior : List Declaration := [.point aliasPoint,.family NestedRose.listBlock]

end VLean.FamilySoundness.NestedRejection
