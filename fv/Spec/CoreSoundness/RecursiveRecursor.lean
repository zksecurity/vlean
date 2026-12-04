import Spec.Rules.RecursiveRecursor
import Spec.CoreSoundness.Recursive
import Spec.CoreSoundness.Recursor
import Spec.CoreSoundness.RecursorK
import Spec.CoreSoundness.Quotient

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core
open VLean.Core.Recursive (Fact Derivation BaseRow)

-- added: the fabricated constructor uses the universe arity of the structure family.
def etaArity (ds : ProjectionRows.Declarations) (c : Nat) (us : List Level) : Prop :=
  us.length = ds.universeCount c

abbrev EtaStep (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :=
  StructureRows.EtaMajorWith (etaArity ds) ds (Core.Recursive.DefEq facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts)

-- The installed rule's level and parameter comparands are the arguments of the major
-- binder in the recursor type, at the declared universe arity, after supplying the prefix, indices and major.
-- This identifies declaration syntax, including the pins on a nested recursor rule.
structure RecursorDomainAgreement (s : Environment) (ds : RecursorRows.Declarations)
    (n : Names) (env : ConLeche.Env) : Prop where
  domain : ∀ r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl,
    s.recData r p i rank → ds.recItem r j nf k rhs → ds.ctorOf k c ord → ds.ctorData k np fields q →
    env.find? (n.constant r) = some (.recInfo cv (p + i) p ik rules) →
    env.find? (n.constant k) = some (.ctorInfo cc np count (n.constant c)) →
    rules.find? (fun v => v.ctor == n.constant k) = some rl →
    ∀ us args major dom body lvls, us.length = cv.levelParams.length → args.length = p + i → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us) args = some (.forallE dom body) →
      dom.getAppFn = .const (n.constant c) lvls →
      ConLeche.recFireComparands rl np cv.levelParams us cc.levelParams (args ++ [major]) p =
        (lvls, dom.getAppArgs.take np)

-- Walk an instantiated telescope in application order, recording each opened body.
inductive PeelArgs (cert : Expr → Expr → Prop) : Expr → List Expr → Expr → Prop where
  | nil (t : Expr) : PeelArgs cert t [] t
  | step (a b next x out : Expr) (xs : List Expr) (argument : cert x a) (opening : Inst b [x] 0 next)
      (rest : PeelArgs cert next xs out) : PeelArgs cert (.pi a b) (x :: xs) out

def IotaCertificate (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (d : RecursorRows.Row) : Prop :=
  ∃ (c j q : Nat) (rt recTail recInstance dom body ct ctorInstance residual : Expr) (vs : List Level)
    (params indices residualParams residualIndices : List Expr) (h : Expr),
    -- added: the admitted recursor and constructor lookups fix the two telescopes and constructor arities.
    ds.ctorOf d.ctorSlot c j ∧ ds.ctorData d.ctorSlot d.ctorPrefix.length d.fields.length q ∧
    s.constType d.recSlot d.levels.length rt d.provider ∧ PiTail rt (d.prefix.length + d.indices.length + 1) recTail ∧
    -- added: the generated recursor type has exposed Pi binders for its prefix, indices and major.
    LInst rt d.levels recInstance ∧ PeelArgs (fun _ _ => True) recInstance (d.prefix ++ d.indices) (.pi dom body) ∧
    -- added: a well-typed major has its family's universe instance and definitionally equal parameters.
    Spine dom (.const c vs) (params ++ indices) ∧ params.length = d.ctorPrefix.length ∧
    (d.ctorLevels = vs ∨ LevelEqArray d.ctorLevels vs) ∧
    ParameterPairs (fun x y => ∃ mode, Core.Recursive.DefEq facts x y mode) d.ctorPrefix params ∧
    -- added: typed constructor arguments check at their domains; this walk requires exposed Pi binders.
    s.constType d.ctorSlot vs.length ct q ∧ LInst ct vs ctorInstance ∧
    PeelArgs (fun x a => ∃ t, Core.Recursive.Check facts x t ∧
      (t ≠ a → ∃ mode, Core.Recursive.DefEq facts t a mode)) ctorInstance (d.ctorPrefix ++ d.fields) residual ∧
    -- added: indices in the constructor result convert to the indices supplied to the recursor.
    (d.indices ≠ [] → Spine residual h (residualParams ++ residualIndices) ∧
      residualParams.length = d.ctorPrefix.length ∧
      ParameterPairs (fun x y => ∃ mode, Core.Recursive.DefEq facts x y mode) residualIndices d.indices)

def FiringCase (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (d : RecursorRows.Row) : Prop :=
  IotaData s ds d ∨ IotaCertificate s ds facts d

abbrev IotaKind := RecursorRows.IotaKind

def kCondition (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (w : RecursorRows.Row) (ty : Expr) : Prop :=
  -- added: the constructor prefix contains exactly its parameters.
  ∃ q, ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q ∧
  -- added: the stored recursor type has binders through the major position.
  ∃ rt rest, s.constType w.recSlot w.levels.length rt w.provider ∧
    PiTail rt (w.prefix.length + w.indices.length + 1) rest ∧
  -- added: the kernel sets K only for a predicate whose result universe normalizes to zero.
  ∃ sort, Core.Recursive.Infer facts ty sort ∧
    ∃ l, (sort = .sort l ∨ Core.Recursive.Red facts sort (.sort l)) ∧ l.isZero = true

def representativeCondition (inputs : Fact → Prop) (w : QuotientRows.Row) (u : Level) : Prop :=
  -- added: a typed representative checks at its constructor carrier, already compared with the eliminator carrier.
  Pos u ∨ ∃ a t, Get w.prefix 0 a ∧ Core.Recursive.Check inputs w.x t ∧
    (t ≠ a → ∃ mode, Core.Recursive.DefEq inputs t a mode)

def checkedFull (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : Core.Recursive.FullConditions where
  core := checkedCore s ds.toDeclarations inputs
  etaArity := etaArity ds.toDeclarations
  -- added: a positive former permits the fast case. Otherwise certify the constructor spine.
  firing := FiringCase s ds inputs
  kCheck := kCondition s ds inputs
  representative := representativeCondition inputs

abbrev IotaStep (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) :=
  RecursorRows.ReductionWith (FiringCase s ds inputs) (kCondition s ds inputs) s ds
    (Core.Recursive.iotaBuses ds inputs (etaArity ds.toDeclarations))

abbrev LiftStep (source : Environment) (inputs : Fact → Prop) :=
  QuotientRows.ReductionWith (representativeCondition inputs) source (Core.Recursive.Red inputs) (Core.Recursive.DefEq inputs) .lift

abbrev FullRow (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) :=
  Core.Recursive.FullRowWith (checkedFull s ds inputs) s ds inputs

abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Derivation (FullRow s ds)

-- A witness names the row at the root and supplies derivations for its input facts.
def UsesIota (s : Environment) (ds : RecursorRows.Declarations) (k : IotaKind) (e t : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => IotaStep s ds inputs k e t

def UsesGuard (s : Environment) (ds : RecursorRows.Declarations) (k : RecursorRows.GuardKind)
    (e : Expr) (flag : Bool) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => RecursorRows.GuardAt s ds (Core.Recursive.buses ds inputs) k e flag

abbrev UsesProjection (s : Environment) (ds : RecursorRows.Declarations) :=
  Core.Recursive.ProjectionRoot s ds (checkedFull s ds)

abbrev UsesStructure (s : Environment) (ds : RecursorRows.Declarations) :=
  Core.Recursive.StructureRoot s ds (checkedFull s ds)

def UsesProjectionTyping (s : Environment) (ds : RecursorRows.Declarations) (full : Bool) (c i : Nat) (x out : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs =>
    ProjectionType s ds.toDeclarations (if full then Core.Recursive.Check inputs else Core.Recursive.Infer inputs)
      (Core.Recursive.Infer inputs) (Core.Recursive.Red inputs) c i x out ∧ closedPair (.proj c i x) out

def ClaimsFor (V : Type _) [ConLeche.SetTheory V] (facts : Fact → Prop)
    (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (r : Reindexing) : Prop :=
  let tr := term names r.index
  (∀ a b, facts (.red a b) → Scoped r.available a →
    ConLeche.Model.Rules.RedSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a b mode, facts (.defeq a b mode) → Scoped r.available a → Scoped r.available b →
    ConLeche.Model.Rules.DefEqSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a t, facts (.check a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemFull m.M φ r.depth (tr a) (tr t)) ∧
  (∀ a t, facts (.infer a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemIO m.M φ r.depth (tr a) (tr t))


abbrev FullClaims (V : Type _) [ConLeche.SetTheory V] (source : Environment) (ds : RecursorRows.Declarations)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (r : Reindexing) := ClaimsFor V (Full source ds) names env m φ r

-- The admission facts used by all four semantic claims over the same source and tables.
structure Agreements (source : Environment) (ds : RecursorRows.Declarations) (names : Names)
    (env : ConLeche.Env) : Prop where
  environment : EnvironmentAgreement source names env
  projection : ProjectionAgreement ds.toDeclarations names env
  projectionBodies : ProjectionBodiesAgree ds.toDeclarations names env
  structureEta : StructureAgreement ds.toDeclarations names env
  recursor : RecursorAgreement source ds names env
  recursorDomain : RecursorDomainAgreement source ds names env
  recursorK : RecursorKAgreement source ds names env
  quotientLift : QuotientLiftAgreement source names
  quotientInd : QuotientIndAgreement source names

abbrev Base (s : Environment) := Derivation (BaseRow s checkedBase)

end VLean.CoreSoundness.Recursive

namespace VLean.CoreSoundness.Checked
open VLean.Core
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.Red (CoreSoundness.Recursive.Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.Check (CoreSoundness.Recursive.Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.Infer (CoreSoundness.Recursive.Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.DefEq (CoreSoundness.Recursive.Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.Normal (CoreSoundness.Recursive.Full s ds)
abbrev Stuck (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.Stuck (CoreSoundness.Recursive.Full s ds)
abbrev NatSafe (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.NatSafe (CoreSoundness.Recursive.Full s ds)
abbrev StringExpansion (s : Environment) (ds : RecursorRows.Declarations) := Core.Recursive.StringExpansion (CoreSoundness.Recursive.Full s ds)
end VLean.CoreSoundness.Checked
