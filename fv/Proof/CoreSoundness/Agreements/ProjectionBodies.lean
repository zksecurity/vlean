/- Identify the dependent field types in an installed projection table. -/
import Proof.CoreSoundness.Agreements.Projection
import Spec.Rules.ProjectionPremises
import Spec.Rules.InductiveStructural

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- The installed projection body is the corresponding field domain of the stored constructor.
-- This compares two operations on declaration syntax, without reference to typing or evaluation.
def ProjectionBodiesAgree (ds : ProjectionRows.Declarations) (names : Names) (env : ConLeche.Env) : Prop :=
  ∀ c k np nf q rf, ds.ctorOf k c 0 → ds.indData c np 0 1 rf → ds.ctorData k np nf q →
  ∀ tbl cv p f T, env.findTable? (names.constant c) = some tbl →
    env.find? (names.constant k) = some (.ctorInfo cv p f T) →
  ∀ i, i < nf → ∀ (us : List ConLeche.Level) (ps : List ConLeche.Expr) (x : ConLeche.Expr),
    us.length = tbl.levelParams.length → ps.length = np →
    x.looseBVarsBounded 0 = true → (∀ a ∈ ps, a.looseBVarsBounded 0 = true) →
    ∀ a b, ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us)
        (ps ++ ConLeche.etaProjs (names.constant c) x i) = some (.forallE a b) →
      (tbl.entry i).typeAt us ps x = a

end VLean.CoreSoundness
