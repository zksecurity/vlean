import Spec.CoreSoundness.Projection
import Spec.CoreSoundness.ProjectionGuard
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

def projectionTypeCondition (s : Environment) (infer red : Expr → Expr → Prop) :
    ProjectionRows.TypeCondition := fun c i kt us params indices =>
  -- added: the table laws cover unindexed structures. The kernel also accepts hand-built indexed projections.
  indices = [] ∧ ∃ ft p count u,
    -- added: authenticate the family former at the universe arity of its instance.
    s.constType c us.length ft p ∧
    -- added: data projections need a syntactic former sort; proof fields can use the opened telescope.
    ((PiTail ft count (.sort u) ∧ u.isZero = false) ∨ ProjectionGuard infer red kt us params.length i)

abbrev ProjectionType (s : Environment) (ds : ProjectionRows.Declarations) (typing infer red : Expr → Expr → Prop) :=
  ProjectionRows.TypeRowWith (projectionTypeCondition s infer red) s ds typing infer red

end VLean.CoreSoundness
