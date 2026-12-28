/- The three permissions denote fixed records. The family pins include iota
   preimages because a family member address binds the complete interface. -/
import Spec.EndToEnd
import Proof.EndToEnd.Encoder.Declaration
import ConLeche.Kernel.StdAxioms

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

private def iffRule : RecRule :=
  let prop := Expr.sort .zero
  let motive := Expr.forallE (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0))
    (.sort (.param BasisDSL.uN))
  let implication := fun a b => Expr.forallE (.bvar a) (.bvar b)
  ⟨iffIntroName, 2, .plain,
    .lam prop (.lam prop (.lam motive (.lam iffRecIntro
      (.lam (implication 3 3) (.lam (implication 3 5) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))))⟩

private def nonemptyRule : RecRule :=
  let u := Level.param BasisDSL.uN
  let motive := Expr.forallE (.app (.const nonemptyName [u]) (.bvar 0)) (.sort .zero)
  let minor := Expr.forallE (.bvar 1)
    (.app (.bvar 1) (.app (.app (.const nonemptyIntroName [u]) (.bvar 2)) (.bvar 0)))
  ⟨nonemptyIntroName, 1, .plain,
    .lam (.sort u) (.lam motive (.lam minor (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)))))⟩

private def setRules (r : ConstantInfo) (rules : List RecRule) : ConstantInfo :=
  match r with
  | .recInfo cv major pre k _ => .recInfo cv major pre k rules
  | _ => r

def iffBlock : List ConstantInfo := [iffA, iffIntroA, setRules iffRecA [iffRule]]
def nonemptyBlock : List ConstantInfo := [nonemptyA, nonemptyIntroA, setRules nonemptyRecA [nonemptyRule]]

def permissionRecord : Permission → ConstantVal
  | .propext => propextA
  | .choice => choiceA
  | .quotSound => quotSoundA.toConstantVal

def permissionDeps : Permission → List Declaration
  | .propext => [.indDecl eqBasis 2, .indDecl iffBlock 2]
  | .choice => [.indDecl nonemptyBlock 1]
  | .quotSound => [.indDecl eqBasis 2, .quotDecl .type quotA.toConstantVal,
      .quotDecl .ctor quotMkA.toConstantVal]

def matchesConstant (actual expected : ConstantVal) : Bool :=
  actual.levelParams.length == expected.levelParams.length &&
    actual = expected.atLps actual.levelParams

def matchesFamily (actual expected : List ConstantInfo) : Bool :=
  let isRecursor := fun | ConstantInfo.recInfo .. => true | _ => false
  let nonRecNames := fun cs => (cs.filter (fun c => !isRecursor c)).map ConstantInfo.name
  actual.length == expected.length && nonRecNames actual == nonRecNames expected &&
    expected.all (fun pin => (actual.find? (fun c => c.name == pin.name)).any
      (fun c => pinCopyOk c pin))

private def permissionProgram (p : Permission) : Build Preimage := do
  let addresses ← (permissionDeps p).foldlM (fun addresses d => do
    match d with
    | .indDecl cs np =>
      let b ← liftOption (inspectBlock cs np)
      return (← blockAddresses addresses b) ++ addresses
    | .quotDecl _ cv =>
      let (a, _) ← simpleHashes addresses d
      return (cv.name, ⟨a, cv.levelParams.length, none, none⟩) :: addresses
    | _ => failure) []
  return (← axiomPreimage addresses (permissionRecord p)).2

set_option maxHeartbeats 2000000 in
private theorem permissionProgramDefined (p : Permission) :
    ((permissionProgram p).run {}).isSome := by
  cases p <;> cbv

/-- Hash the canonical axiom, with the same oracle as its prerequisites. -/
def axiomAddress (p : Permission) : OracleComp forwardSpec Digest := do
  let (address, schedule) := ((permissionProgram p).run {}).get (permissionProgramDefined p)
  executeObject (← execute schedule) address

end VLean.EndToEnd.Encoder
