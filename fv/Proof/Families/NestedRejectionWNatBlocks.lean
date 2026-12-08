import Spec.TermAdmission.Admitted
import Proof.Families.NaturalExample
import Proof.Families.NestedRejectionBlocks

/-!
# The `W`/`Nat` data of the class-agreement control

The Lean source (`experiments/nested-class-agreement/Counterexample.lean`):

```lean
inductive W (α β : Type) : Type
  | mk : (β → W α β) → W α β
def N : Type := Nat
inductive T : Type
  | node : W T Nat → W T N → T
```

The preceding history is the canonical `Nat` family (`Example.Natural.block`, slots 0–3), the
ordinary recursive family `W` (slots 4–6) and the definition `N` (slot 7). `T` is the public nested
block at slots 8–12, transcribed from the Lean 4.36.0 export (`Counterexample.ndjson`): `T.rec_1`
eliminates `W T Nat` and `T.rec_2` eliminates `W T N`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission

abbrev natBlock : Block := Example.Natural.block

def wName : ConLeche.Name := .str .anonymous "W"
def nName : ConLeche.Name := .str .anonymous "N"

/-! ## `W` -/

def natE : Expr := .const 0 []
def wE : Expr := .const 4 []
def wmkE : Expr := .const 5 []
def nE : Expr := .const 7 []
def typeE : Expr := .sort one

def wType : Expr := .pi typeE (.pi typeE typeE)
def wmkType : Expr :=
  .pi typeE (.pi typeE (.pi (.pi (.bvar 0) (apps wE [.bvar 2,.bvar 1])) (apps wE [.bvar 2,.bvar 1])))
def wMinorType : Expr :=
  .pi (.pi (.bvar 1) (apps wE [.bvar 3,.bvar 2]))
    (.pi (.pi (.bvar 2) (.app (.bvar 2) (.app (.bvar 1) (.bvar 0))))
      (.app (.bvar 2) (apps wmkE [.bvar 4,.bvar 3,.bvar 1])))
def wMotiveType : Expr := .pi (apps wE [.bvar 1,.bvar 0]) (.sort (.param 0))
def wRecType : Expr :=
  .pi typeE (.pi typeE (.pi wMotiveType (.pi wMinorType
    (.pi (apps wE [.bvar 3,.bvar 2]) (.app (.bvar 2) (.bvar 0))))))
def wRhs : Expr :=
  .lam typeE (.lam typeE (.lam wMotiveType (.lam wMinorType
    (.lam (.pi (.bvar 2) (apps wE [.bvar 4,.bvar 3]))
      (apps (.bvar 1) [.bvar 0,.lam (.bvar 3)
        (.app (apps (.const 6 [.param 0]) [.bvar 5,.bvar 4,.bvar 3,.bvar 2]) (.app (.bvar 1) (.bvar 0)))])))))

def wmkCtor : Constructor := ⟨⟨5,wName.str "mk",wmkType⟩,1,wRhs⟩
def wMember : Member := ⟨⟨4,wName,wType⟩,0,[wmkCtor],⟨6,wName.str "rec",wRecType⟩,false⟩
def wBlock : Block := ⟨0,2,[wMember],true,true⟩

/-- `def N : Type := Nat`. -/
def nPoint : Point := ⟨7,nName,0,typeE,.definition natE⟩

abbrev wnatPrior : List Declaration := [.point nPoint,.family wBlock,.family natBlock]

/-! ## `T` -/

def tE : Expr := .const 8 []
def nodeE : Expr := .const 9 []
def wOf (x : Expr) : Expr := apps wE [tE,x]
def wmkOf (x : Expr) : Expr := apps wmkE [tE,x]

/-- The three motives, then the `node`, `W.mk` (at `Nat`) and `W.mk` (at `N`) minors. -/
def tPrefix : List Expr :=
  let u := Level.param 0
  [ .pi tE (.sort u),
    .pi (wOf natE) (.sort u),
    .pi (wOf nE) (.sort u),
    .pi (wOf natE) (.pi (wOf nE) (.pi (.app (.bvar 3) (.bvar 1)) (.pi (.app (.bvar 3) (.bvar 1))
      (.app (.bvar 6) (apps nodeE [.bvar 3,.bvar 2]))))),
    .pi (.pi natE (wOf natE)) (.pi (.pi natE (.app (.bvar 4) (.app (.bvar 1) (.bvar 0))))
      (.app (.bvar 4) (.app (wmkOf natE) (.bvar 1)))),
    .pi (.pi nE (wOf nE)) (.pi (.pi nE (.app (.bvar 4) (.app (.bvar 1) (.bvar 0))))
      (.app (.bvar 4) (.app (wmkOf nE) (.bvar 1)))) ]

def tRec (r : Nat) : Expr := .const r [.param 0]
def prefixArgs : List Expr := [.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]

def tRecType : Expr := tPrefix.foldr Expr.pi (.pi tE (.app (.bvar 6) (.bvar 0)))
def tRec1Type : Expr := tPrefix.foldr Expr.pi (.pi (wOf natE) (.app (.bvar 5) (.bvar 0)))
def tRec2Type : Expr := tPrefix.foldr Expr.pi (.pi (wOf nE) (.app (.bvar 4) (.bvar 0)))

def nodeRhs : Expr :=
  tPrefix.foldr Expr.lam (.lam (wOf natE) (.lam (wOf nE)
    (apps (.bvar 4) [.bvar 1,.bvar 0,.app (apps (tRec 11) prefixArgs) (.bvar 1),
      .app (apps (tRec 12) prefixArgs) (.bvar 0)])))
def rec1Rhs : Expr :=
  tPrefix.foldr Expr.lam (.lam (.pi natE (wOf natE))
    (apps (.bvar 2) [.bvar 0,.lam natE (.app (apps (tRec 11) prefixArgs) (.app (.bvar 1) (.bvar 0)))]))
def rec2Rhs : Expr :=
  tPrefix.foldr Expr.lam (.lam (.pi nE (wOf nE))
    (apps (.bvar 1) [.bvar 0,.lam nE (.app (apps (tRec 12) prefixArgs) (.app (.bvar 1) (.bvar 0)))]))

/-- `inductive T | node : W T Nat → W T N → T`, with its three exported recursors. -/
def tBlock : PublicBlock :=
  ⟨⟨0,0,[⟨⟨8,tName,typeE⟩,0,
    [⟨⟨9,tName.str "node",.pi (wOf natE) (.pi (wOf nE) tE)⟩,2,nodeRhs⟩],
    ⟨10,tName.str "rec",tRecType⟩,false⟩],true,true⟩,
    [⟨⟨11,tName.str "rec_1",tRec1Type⟩,0,[⟨5,1,rec1Rhs⟩]⟩,
     ⟨⟨12,tName.str "rec_2",tRec2Type⟩,0,[⟨5,1,rec2Rhs⟩]⟩]⟩

end VLean.FamilySoundness.NestedRejection
