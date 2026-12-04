import Spec.CoreSoundness.Projection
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
def ProjectionTypeRow (s : Environment) (ds : ProjectionRows.Declarations)
    (typing : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted ft : Expr) (k nf q rf p count : Nat) (us : List Level)
    (params fields : List Expr) (u : Level), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧
    -- added: the index list in this family spine is empty.
    Spine family (.const c us) params ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ Red s ty family) ∧
    -- added: the family is unindexed, as required by the projection table.
    ds.indData c params.length 0 1 rf ∧ ds.ctorData k params.length nf q ∧
    s.constType k us.length ctorTy q ∧
    ProjectionRows.Result (Infer s) (Red s) c x family shifted (params ++ fields) params.length out ∧
    -- added: the simplified constructor instance is also the plain syntactic instance.
    LInst ctorTy us shifted ∧
    -- added: certify the raw family former has a result sort whose stored zero flag is false.
    s.constType c us.length ft p ∧ PiTail ft count (.sort u) ∧ u.isZero = false

-- Parameters and earlier fields are consumed by the ordinary ProjResult cursor.
def ProjectionTypeWith (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop)
    (instanceCheck : Expr → List Level → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted ft : Expr) (k nf q rf p count : Nat) (us : List Level)
    (params fields : List Expr) (u : Level), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧
    -- added: the index list in this family spine is empty.
    Spine family (.const c us) params ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    -- added: the family is unindexed, as required by the projection table.
    ds.indData c params.length 0 1 rf ∧ ds.ctorData k params.length nf q ∧
    s.constType k us.length ctorTy q ∧
    ProjectionRows.Result infer red c x family shifted (params ++ fields) params.length out ∧
    instanceCheck ctorTy us shifted ∧
    -- added: certify the raw family former has a result sort whose stored zero flag is false.
    s.constType c us.length ft p ∧ PiTail ft count (.sort u) ∧ u.isZero = false

-- Universe simplification in LInstS is valid throughout the constructor telescope.
def ProjectionType (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeWith s ds typing infer red (fun _ _ _ => True) c i x out

inductive ProjectionTyping (s : Environment) (ds : ProjectionRows.Declarations) : Bool → Expr → Expr → Prop where
  | check_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Check s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds true (.proj c i x) out
  | infer_proj (c i : Nat) (x out : Expr) (row : ProjectionType s ds (Infer s) (Infer s) (Red s) c i x out)
      (closed : closedPair (.proj c i x) out) : ProjectionTyping s ds false (.proj c i x) out

end VLean.CoreSoundness
