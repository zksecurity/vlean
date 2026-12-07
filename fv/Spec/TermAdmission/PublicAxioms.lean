/- Non-standard axioms ask for a value in their declared type in every
prefix model respecting the earlier choices. A choice must allow the later
axiom choices. Standard axiom shapes and their prerequisites are checked in
the preceding declarations, not in an auxiliary model environment. -/
import Spec.TermAdmission.Translation
import ConLeche.IsModel
import ConLeche.Kernel.StdAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory

-- The standard pins use exact signatures at positional universe names.
-- The family records must also have the kinds and roles used by StdAxioms.
def HasStandardRecord (records : List ConLeche.ConstantInfo) (pin : ConLeche.ConstantInfo) : Prop :=
  ∃ ps, ps.length = pin.toConstantVal.levelParams.length ∧ ps.Nodup ∧
    ∃ c ∈ records, c.toConstantVal = pin.toConstantVal.atLps ps ∧
      match c, pin.atLps ps with
      | .indInfo _ _, .indInfo _ _ => True
      | .ctorInfo _ np nf owner, .ctorInfo _ np' nf' owner' =>
        np = np' ∧ nf = nf' ∧ owner = owner'
      | .recInfo _ major pre k rs, .recInfo _ major' pre' k' rs' =>
        major = major' ∧ pre = pre' ∧
        (rs' = [] ∨ k = k' ∧ rs = rs')
      | _, _ => False

def StandardAxiom (prior : List Declaration) (p : Point) : Prop :=
  let records := ConLeche.constantsOf (translate prior)
  let cv := inputValue (inputNames prior) p.name p.universes p.type
  let hasSignature := fun pin : ConLeche.ConstantVal =>
    p.universes = pin.levelParams.length ∧ cv = pin.atLps cv.levelParams
  let eq := ∀ pin ∈ ConLeche.eqBasis, HasStandardRecord records pin
  p.value = .axiomDecl ∧
    ((hasSignature ConLeche.propextA ∧ eq ∧
        HasStandardRecord records ConLeche.iffA ∧
        HasStandardRecord records ConLeche.iffIntroA ∧
        HasStandardRecord records ConLeche.iffRecA) ∨
      (hasSignature ConLeche.choiceA ∧
        HasStandardRecord records ConLeche.nonemptyA ∧
        HasStandardRecord records ConLeche.nonemptyIntroA ∧
        HasStandardRecord records ConLeche.nonemptyRecA) ∨
      (hasSignature ConLeche.quotSoundA.toConstantVal ∧ eq ∧
        HasStandardRecord records ConLeche.quotA ∧
        HasStandardRecord records ConLeche.quotMkA))

open Classical in
noncomputable def SequentialAxioms (V : Type _) [ConLeche.SetTheory V] :
    List Declaration → List Declaration → List (ConLeche.ConstantVal × (List Nat → V)) → Prop
  | [], _, _ => True
  | d :: rest, prior, chosen =>
    match d with
    | .point p =>
      if p.value = .axiomDecl ∧ ¬ StandardAxiom prior p then
        let cv := inputValue (inputNames prior) p.name p.universes p.type
        ∀ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate prior)) →
          (∀ c ∈ chosen, ∀ vs, vs.length = c.1.levelParams.length → model c.1.name vs = c.2 vs) →
          ∃ v : List Nat → V, (∀ vs, vs.length = cv.levelParams.length →
            v vs ∈ˢ ConLeche.Expr.eval model (ConLeche.Level.assign cv.levelParams vs)
              ConLeche.σ₀ ConLeche.ρ₀ cv.type) ∧
            SequentialAxioms V rest (d :: prior) ((cv,v) :: chosen)
      else SequentialAxioms V rest (d :: prior) chosen
    | _ => SequentialAxioms V rest (d :: prior) chosen

def AxiomHypothesis (V : Type _) [ConLeche.SetTheory V] (history : List Declaration) : Prop :=
  SequentialAxioms V history.reverse [] []

def StandardAxiomsOnly (history : List Declaration) : Prop :=
  ∀ later p prior, history = later ++ .point p :: prior →
    p.value = .axiomDecl → StandardAxiom prior p

end VLean.TermAdmission
