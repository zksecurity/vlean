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

-- Parameters and earlier fields are consumed by the ordinary ProjResult cursor.
def ProjectionTypeUsing (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop)
    (instanceCheck : Expr → List Level → Expr → Prop)
    (guard : Expr → List Level → Nat → Nat → Expr → Nat → Level → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted ft : Expr) (k nf q rf p count : Nat) (us : List Level)
    (params fields : List Expr) (u : Level), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧
    -- added: known restriction for indexed single-constructor families accepted by infer_proj.
    Spine family (.const c us) params ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    -- added: indexed families lack a projection typing law at params ++ indices.
    ds.indData c params.length 0 1 rf ∧ ds.ctorData k params.length nf q ∧
    s.constType k us.length ctorTy q ∧
    ProjectionRows.Result infer red c x family shifted (params ++ fields) params.length out ∧
    instanceCheck ctorTy us shifted ∧
    -- added: authenticate the family former at the universe arity already checked for its instance.
    s.constType c us.length ft p ∧ guard ctorTy us params.length i ft count u

-- Preserve the specialization that always asks for the former's raw result sort.
def ProjectionTypeWith (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop)
    (instanceCheck : Expr → List Level → Expr → Prop)
    (guard : Expr → List Level → Nat → Nat → Level → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeUsing s ds typing infer red instanceCheck
    (fun kt us np i ft count u => PiTail ft count (.sort u) ∧ guard kt us np i u) c i x out

-- Original projection predicate, with both its plain-instance and raw-sort restrictions.
-- ProjectionProof.plainProjection_iff checks the specialization against the original definition.
def ProjectionTypeRow (s : Environment) (ds : ProjectionRows.Declarations)
    (typing : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeWith s ds typing (Infer s) (Red s) LInst (fun _ _ _ _ u => u.isZero = false) c i x out

-- Universe simplification in LInstS is valid throughout the constructor telescope.
def ProjectionType (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeUsing s ds typing infer red (fun _ _ _ => True)
    -- added: the fast path needs a syntactic former sort. Generic proof fields can also use a reducible former.
    (fun ctorTy us np idx ft count u =>
      (PiTail ft count (.sort u) ∧ u.isZero = false) ∨ ProjectionGuard infer red ctorTy us np idx) c i x out

inductive ProjectionTyping (s : Environment) (ds : ProjectionRows.Declarations) : Bool → Expr → Expr → Prop where
  | check_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Check s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds true (.proj c i x) out
  | infer_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Infer s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds false (.proj c i x) out

end VLean.CoreSoundness
