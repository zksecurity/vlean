/-
DRAFT: the statement below is not registered with comparator.
No theorem of TermAdmission or any other challenge depends on it.

The fixed public syntax of the nested certificate witness. The prior
UserList family occupies slots 0–3. Rose, node, rec and rec_1 occupy 4–7.
Universe parameter 0 of each Rose recursor is its motive level.
-/
import Spec.Rules.Families.Nested
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested Core.Admission

def listName : ConLeche.Name := .str .anonymous "UserList"
def roseName : ConLeche.Name := .str .anonymous "Rose"
def one : Level := .succ .zero
def familyUniverse : Level := .param 0

def source : SourceGroup :=
  let sort := Expr.sort (.succ familyUniverse)
  let family (a : Expr) := Expr.app (.const 0 [familyUniverse]) a
  ⟨1,1,[⟨⟨0,listName,.pi sort sort⟩,0,
    [⟨1,listName.str "nil",.pi sort (family (.bvar 0))⟩,
     ⟨2,listName.str "cons",.pi sort (.pi (.bvar 0)
          (.pi (family (.bvar 1)) (family (.bvar 2))))⟩]⟩],true⟩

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

/-- The example asks for compilation and restoration of the complete public
record above, over an admitted UserList, then the exact public observations.
It does not add Rose to the ordinary admission history. -/
def witnessStatement : Prop :=
  ∃ (before after : Context) (h : Admitted before) (prior : Block)
    (c : Compiler) (shadow : Block) (layout : MutualLayout) (aux : List Auxiliary),
    h.declarations = [.family prior] ∧
    (⟨prior.numParams, prior.numUniverses,
      prior.members.map fun m => ⟨m.former,m.numIndices,m.ctors.map (·.toConstant)⟩,
      prior.recursive⟩ : SourceGroup) = source ∧
    c.before = before ∧ c.sources = [source] ∧
    Certificate (fun _ _ => none) (fun _ => none) c block shadow layout aux after ∧
    (∀ e ∈ block.original.entries, ∃ q, after.1.constType e.constant.index e.universes e.constant.type q) ∧
    (∃ q, after.1.constType 7 1 auxType q) ∧
    after.2.indData 4 0 0 1 1 ∧ after.2.ctorOf 5 4 0 ∧
    (∃ q, after.2.ctorData 5 0 1 q) ∧
    (∃ q, after.1.recData 6 5 0 q) ∧ (∃ q, after.1.recData 7 5 0 q) ∧
    after.2.recItem 6 0 1 5 nodeRhs ∧ after.2.recItem 7 0 0 1 nilRhs ∧
    after.2.recItem 7 1 2 2 consRhs

end VLean.FamilySoundness.NestedRose
