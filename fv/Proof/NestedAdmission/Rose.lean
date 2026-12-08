/- The complete public Rose interface and the closed iota test of the nested
witnesses in Proof/NestedAdmission/Witnesses.lean. Slot indices refer to its
preceding UserList. -/
import Spec.Rules.Families.NestedPublicData
import Spec.Rules.Families.Opening

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested

def listName : ConLeche.Name := .str .anonymous "UserList"
def roseName : ConLeche.Name := .str .anonymous "Rose"
def one : Level := .succ .zero

def rose : Expr := .const 4 []
def children : Expr := .app (.const 0 [.zero]) rose
def nodeHead : Expr := .const 5 []
def nilValue : Expr := .app (.const 1 [.zero]) rose
def consHead : Expr := .app (.const 2 [.zero]) rose

/-- Two motives then the node, nil and cons minors. The dependent
domains are in binder order, in de Bruijn syntax. -/
def prefixDomains : List Expr :=
  let motiveLevel := Level.param 0
  [ .pi rose (.sort motiveLevel),
    .pi children (.sort motiveLevel),
    .pi children (.pi (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 3) (.app nodeHead (.bvar 1)))),
    .app (.bvar 1) nilValue,
    .pi rose (.pi children (.pi (.app (.bvar 5) (.bvar 1))
      (.pi (.app (.bvar 5) (.bvar 1))
        (.app (.bvar 6) (apps consHead [.bvar 3,.bvar 2]))))) ]

def recType : Expr := prefixDomains.foldr Expr.pi (.pi rose (.app (.bvar 5) (.bvar 0)))
def auxType : Expr := prefixDomains.foldr Expr.pi (.pi children (.app (.bvar 4) (.bvar 0)))

def call (r : Nat) (args : List Expr) (x : Expr) : Expr :=
  .app (apps (.const r [.param 0]) args) x

/-- The selected node minor gets the recursive call on its list of children. -/
def nodeRhs : Expr :=
  prefixDomains.foldr Expr.lam (.lam children (apps (.bvar 3)
    [.bvar 0,call 7 [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1] (.bvar 0)]))

def nilRhs : Expr := prefixDomains.foldr Expr.lam (.bvar 1)

/-- The selected cons minor gets a Rose call and a specialized List call. -/
def consRhs : Expr :=
  let args : List Expr := [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  prefixDomains.foldr Expr.lam (.lam rose (.lam children
    (apps (.bvar 2) [.bvar 1,.bvar 0,call 6 args (.bvar 1),call 7 args (.bvar 0)])))

def block : PublicBlock :=
  ⟨⟨0,0,[⟨⟨4,roseName,.sort one⟩,0,
    [⟨⟨5,roseName.str "node",.pi children rose⟩,1,nodeRhs⟩],
    ⟨6,roseName.str "rec",recType⟩,false⟩],true,true⟩,
    [⟨⟨7,roseName.str "rec_1",auxType⟩,0,[⟨1,0,nilRhs⟩,⟨2,2,consRhs⟩]⟩]⟩

def nilBranch : Expr := apps consHead [.app nodeHead nilValue,nilValue]

def nilArguments : List Expr :=
  [.lam rose children, .lam children children, .lam children (.lam children nilValue),
    nilBranch, .lam rose (.lam children (.lam children (.lam children nilValue)))]

def auxCall : Expr := apps (.const 7 [one]) (nilArguments ++ [nilValue])

end VLean.FamilySoundness.NestedRose
