/- Translate the four expression judgments to con-leche semantics.
The agreement fields connect abstract declaration facts to stored declarations. -/
import Spec.Rules.Judgments
import Proof.CoreSoundness.ScopeDef
import Proof.CoreSoundness.Agreements.ProjectionBodies
import Proof.CoreSoundness.Agreements.Structure
import Proof.CoreSoundness.Agreements.Recursor
import Proof.CoreSoundness.Agreements.RecursorK
import Proof.CoreSoundness.Agreements.Quotient

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact Full)

-- The installed rule's level and parameter comparands are the arguments of the major
-- binder in the recursor type, at the declared universe arity, after supplying the prefix, indices and major.
-- This identifies declaration syntax, including the pins on a nested recursor rule.
structure RecursorDomainAgreement (s : Environment) (ds : RecursorRows.Declarations)
    (n : Names) (env : ConLeche.Env) : Prop where
  -- Source indices r/k/c name the recursor, constructor and former.
  -- The installed equation comparands must match the levels and parameters
  -- exposed at the major binder after applying the supplied recursor arguments.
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

end VLean.CoreSoundness
