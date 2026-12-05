/- The recursive expression judgments. Local rule premises are checked in the
same finite derivation. Rust links below refer to the core mirror at PR #62. -/
import Spec.Rules.JudgmentRules
import Spec.Rules.ProjectionPremises

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.Core

-- rule/structure.rs::Rule::parameter_pairs, parameter-pairs-nil and parameter-pairs-snoc.
inductive ParameterPairs (eq : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : ParameterPairs eq [] []
  | cons {x y : Expr} {xs ys : List Expr} (head : x ≠ y → eq x y) (tail : ParameterPairs eq xs ys) :
      ParameterPairs eq (x :: xs) (y :: ys)

-- rule/structure.rs::Rule::structure_equality, defeq-struct.
def structureHeadCondition (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : StructureRows.HeadCondition :=
  fun ta ind us params => ∃ family vs ps,
    -- a typed major's type reduces to its family with its own parameters and universe instance.
    (ta = family ∨ Core.Recursive.Red facts ta family) ∧ Spine family (.const ind vs) ps ∧
    -- well-typed instances have the declared arity and convertible levels and parameters.
    vs.length = ds.universeCount ind ∧ (us = vs ∨ LevelEqArray us vs) ∧
    ParameterPairs (fun x y => ∃ m, Core.Recursive.DefEq facts x y m) params ps

-- rule.rs::Rule::equality("unit"), defeq-unit.
def unitCondition (facts : Fact → Prop) (b other : Expr) : Prop :=
  -- a well-typed unit-like structure value cannot be a lambda at a Pi type.
  b.isLam = true → other.isPi = true → Core.Recursive.Check facts b other

-- The conditional constructor-reduction cases use the installed law for a family whose
-- declared result sort is positive at every universe assignment.
-- rule.rs::Rule::former_positive and Rule::iota, former-positive and the constructor iota cases.
def IotaData (s : Environment) (ds : RecursorRows.Declarations) (w : RecursorRows.Row) : Prop :=
  ∃ (c j q ar p count : Nat) (rt rest ft : Expr) (u : Level),
    -- recover the family and check the constructor-prefix length.
    ds.ctorOf w.ctorSlot c j ∧ ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q ∧
    -- check that the recursor type has binders through the major position.
    s.constType w.recSlot w.levels.length rt w.provider ∧
    PiTail rt (w.prefix.length + w.indices.length + 1) rest ∧
    -- peel the family type to a sort and certify it is always positive.
    s.constType c ar ft p ∧ PiTail ft count (.sort u) ∧ Pos u

-- the fabricated constructor uses the universe arity of the structure family.
-- rule/structure.rs::Rule::eta_major, eta-major.
def etaArity (ds : ProjectionRows.Declarations) (c : Nat) (us : List Level) : Prop :=
  us.length = ds.universeCount c

def buses (ds : RecursorRows.Declarations) (facts : Fact → Prop) : RecursorRows.Buses where
  red := Red facts
  infer := Infer facts
  eq := DefEq facts
  stuck := Stuck facts
  natSafe := NatSafe facts
  etaMajor := StructureRows.EtaMajorWith (etaArity ds.toDeclarations) ds.toDeclarations (DefEq facts) (Infer facts) (Red facts)
  stringExpansion := StringExpansion facts

structure FullConditions where
  core : CoreConditions
  etaArity : Nat → List Level → Prop
  firing : RecursorRows.Row → Prop
  kCheck : RecursorRows.Row → Expr → Prop
  representative : QuotientRows.Row → Level → Prop

def iotaBuses (ds : RecursorRows.Declarations) (inputs : Fact → Prop) (arity : Nat → List Level → Prop) :
    RecursorRows.Buses :=
  { buses ds inputs with etaMajor := StructureRows.EtaMajorWith arity ds.toDeclarations (DefEq inputs) (Infer inputs) (Red inputs) }

inductive FullRowWith (conditions : FullConditions) (s : Environment) (ds : RecursorRows.Declarations)
    (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : RowWith conditions.core s ds.toDeclarations inputs f) :
      FullRowWith conditions s ds inputs f
  | iota {k : RecursorRows.IotaKind} {e t : Expr}
      (row : RecursorRows.ReductionWith conditions.firing conditions.kCheck s ds (iotaBuses ds inputs conditions.etaArity) k e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | lift {e t : Expr} (row : QuotientRows.ReductionWith conditions.representative s (Red inputs) (DefEq inputs) .lift e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | ind {e t : Expr} (row : QuotientRows.Induction s (Red inputs) (DefEq inputs) e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (buses ds inputs) w flag) :
      FullRowWith conditions s ds inputs (.stuck w flag)

def corePremises (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) :
    Core.Recursive.CoreConditions where
  base := basePremises
  field := projectionFieldCondition ds
  projection := projectionTypeCondition env (Core.Recursive.Infer facts) (Core.Recursive.Red facts)
  structureHead := structureHeadCondition ds facts
  unit := unitCondition facts

-- Walk an instantiated telescope in application order, recording each opened body.
-- rule/constructor.rs::Rule::peel_args, peel-start, peel-step and peel-checked.
inductive PeelArgs (cert : Expr → Expr → Prop) : Expr → List Expr → Expr → Prop where
  | nil (t : Expr) : PeelArgs cert t [] t
  | step (a b next x out : Expr) (xs : List Expr) (argument : cert x a) (opening : Inst b [x] 0 next)
      (rest : PeelArgs cert next xs out) : PeelArgs cert (.pi a b) (x :: xs) out

-- rule/constructor.rs::Rule::iota_certificate, iota-certificate and iota-certificate-indexed.
def IotaCertificate (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (d : RecursorRows.Row) : Prop :=
  ∃ (c j q : Nat) (rt recTail recInstance dom body ct ctorInstance residual : Expr) (vs : List Level)
    (params indices residualParams residualIndices : List Expr) (h : Expr),
    -- the admitted recursor and constructor lookups fix the two telescopes and constructor arities.
    ds.ctorOf d.ctorSlot c j ∧ ds.ctorData d.ctorSlot d.ctorPrefix.length d.fields.length q ∧
    s.constType d.recSlot d.levels.length rt d.provider ∧ PiTail rt (d.prefix.length + d.indices.length + 1) recTail ∧
    -- the generated recursor type has exposed Pi binders for its prefix, indices and major.
    LInst rt d.levels recInstance ∧ PeelArgs (fun _ _ => True) recInstance (d.prefix ++ d.indices) (.pi dom body) ∧
    -- a well-typed major has its family's universe instance and definitionally equal parameters.
    Spine dom (.const c vs) (params ++ indices) ∧ params.length = d.ctorPrefix.length ∧
    (d.ctorLevels = vs ∨ LevelEqArray d.ctorLevels vs) ∧
    ParameterPairs (fun x y => ∃ mode, Core.Recursive.DefEq facts x y mode) d.ctorPrefix params ∧
    -- typed constructor arguments check at their domains; this walk requires exposed Pi binders.
    s.constType d.ctorSlot vs.length ct q ∧ LInst ct vs ctorInstance ∧
    PeelArgs (fun x a => ∃ t, Core.Recursive.Check facts x t ∧
      (t ≠ a → ∃ mode, Core.Recursive.DefEq facts t a mode)) ctorInstance (d.ctorPrefix ++ d.fields) residual ∧
    -- indices in the constructor result convert to the indices supplied to the recursor.
    (d.indices ≠ [] → Spine residual h (residualParams ++ residualIndices) ∧
      residualParams.length = d.ctorPrefix.length ∧
      ParameterPairs (fun x y => ∃ mode, Core.Recursive.DefEq facts x y mode) residualIndices d.indices)

def FiringCase (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (d : RecursorRows.Row) : Prop :=
  IotaData s ds d ∨ IotaCertificate s ds facts d

abbrev IotaKind := RecursorRows.IotaKind

-- rule.rs::Rule::iota and Rule::iota_k, red-iota-k.
def kCondition (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop)
    (w : RecursorRows.Row) (ty : Expr) : Prop :=
  -- the constructor prefix contains exactly its parameters.
  ∃ q, ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q ∧
  -- the stored recursor type has binders through the major position.
  ∃ rt rest, s.constType w.recSlot w.levels.length rt w.provider ∧
    PiTail rt (w.prefix.length + w.indices.length + 1) rest ∧
  -- the kernel sets K only for a predicate whose result universe normalizes to zero.
  ∃ sort, Core.Recursive.Infer facts ty sort ∧
    ∃ l, (sort = .sort l ∨ Core.Recursive.Red facts sort (.sort l)) ∧ l.isZero = true

-- rule/quotient.rs::Rule::quotient_reduction, red-quot-lift.
def representativeCondition (inputs : Fact → Prop) (w : QuotientRows.Row) (u : Level) : Prop :=
  -- a typed representative checks at its constructor carrier, already compared with the eliminator carrier.
  Pos u ∨ ∃ a t, Get w.prefix 0 a ∧ Core.Recursive.Check inputs w.x t ∧
    (t ≠ a → ∃ mode, Core.Recursive.DefEq inputs t a mode)

def fullPremises (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : Core.Recursive.FullConditions where
  core := corePremises s ds.toDeclarations inputs
  etaArity := etaArity ds.toDeclarations
  -- a positive former permits the fast case. Otherwise certify the constructor spine.
  firing := FiringCase s ds inputs
  kCheck := kCondition s ds inputs
  representative := representativeCondition inputs

abbrev IotaStep (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) :=
  RecursorRows.ReductionWith (FiringCase s ds inputs) (kCondition s ds inputs) s ds
    (Core.Recursive.iotaBuses ds inputs (etaArity ds.toDeclarations))

abbrev LiftStep (source : Environment) (inputs : Fact → Prop) :=
  QuotientRows.ReductionWith (representativeCondition inputs) source (Core.Recursive.Red inputs) (Core.Recursive.DefEq inputs) .lift

abbrev FullRow (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) :=
  Core.Recursive.FullRowWith (fullPremises s ds inputs) s ds inputs

abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Derivation (FullRow s ds)

-- A witness names the row at the root and supplies derivations for its input facts.
def UsesIota (s : Environment) (ds : RecursorRows.Declarations) (k : IotaKind) (e t : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => IotaStep s ds inputs k e t

def UsesGuard (s : Environment) (ds : RecursorRows.Declarations) (k : RecursorRows.GuardKind)
    (e : Expr) (flag : Bool) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => RecursorRows.GuardAt s ds (Core.Recursive.buses ds inputs) k e flag

-- These witnesses select an individual constructor of the shared family rows.
def ProjectionRoot (s : Environment) (ds : RecursorRows.Declarations) (policy : (Fact → Prop) → FullConditions)
    (kind : ProjectionRows.ReductionKind) (e t : Expr) : Prop :=
  Rooted (fun inputs => FullRowWith (policy inputs) s ds inputs) fun inputs =>
    ProjectionRows.ReductionWith (policy inputs).core.field ds.toDeclarations (Red inputs) (StringExpansion inputs) kind e t

def StructureRoot (s : Environment) (ds : RecursorRows.Declarations) (policy : (Fact → Prop) → FullConditions)
    (kind : StructureRows.EqualityKind) (a b : Expr) (mode : Bool) : Prop :=
  Rooted (fun inputs => FullRowWith (policy inputs) s ds inputs) fun inputs =>
    StructureRows.EqualityWith (policy inputs).core.structureHead (policy inputs).core.unit s ds.toDeclarations
      (DefEq inputs) (Infer inputs) (Red inputs) (Normal inputs) kind a b mode

abbrev UsesProjection (s : Environment) (ds : RecursorRows.Declarations) :=
  Core.Recursive.ProjectionRoot s ds (fullPremises s ds)

abbrev UsesStructure (s : Environment) (ds : RecursorRows.Declarations) :=
  Core.Recursive.StructureRoot s ds (fullPremises s ds)

def UsesProjectionTyping (s : Environment) (ds : RecursorRows.Declarations) (full : Bool) (c i : Nat) (x out : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs =>
    ProjectionType s ds.toDeclarations (if full then Core.Recursive.Check inputs else Core.Recursive.Infer inputs)
      (Core.Recursive.Infer inputs) (Core.Recursive.Red inputs) c i x out ∧ closedPair (.proj c i x) out

abbrev Base (s : Environment) := Derivation (BaseRow s basePremises)

end VLean.Core.Recursive

namespace VLean.Core
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Red (Recursive.Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Check (Recursive.Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Infer (Recursive.Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Recursive.DefEq (Recursive.Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Normal (Recursive.Full s ds)
abbrev NatSafe (s : Environment) (ds : RecursorRows.Declarations) := Recursive.NatSafe (Recursive.Full s ds)
abbrev Stuck (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Stuck (Recursive.Full s ds)
abbrev StringExpansion (s : Environment) (ds : RecursorRows.Declarations) := Recursive.StringExpansion (Recursive.Full s ds)
end VLean.Core
