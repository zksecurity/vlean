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
def structureHeadCondition (ds : ProjectionRows.Declarations) (facts : Fact → Prop)
    (ta : Expr) (ind : Nat) (us : List Level) (params : List Expr) : Prop := ∃ family vs ps,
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

def buses (ds : RecursorRows.Declarations) (facts : Fact → Prop) : RecursorRows.Buses where
  red := Red facts
  infer := Infer facts
  eq := DefEq facts
  stuck := Stuck facts
  natSafe := NatSafe facts
  etaMajor := StructureRows.EtaExpansion ds.toDeclarations (DefEq facts) (Infer facts) (Red facts)
  stringExpansion := StringExpansion facts

open VLean.Core.StructureRows (Constructor DeltaFree EtaFields EqualityKind) in
inductive StructureStep (env : Environment) (ds : ProjectionRows.Declarations) (inputs : Fact → Prop) :
    EqualityKind → Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : Infer inputs a ta) (rightType : Infer inputs b tb) (types : ta ≠ tb → DefEq inputs ta tb strict)
      (projections : EtaFields (DefEq inputs) ind a false fields) (leftNormal : Normal inputs a 2) (rightNormal : Normal inputs b 2)
      (checkedHead : structureHeadCondition ds inputs ta ind us params)
      (output : DefEqOutput a b strict mode) : StructureStep env ds inputs .struct a b mode
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : Infer inputs a ty) (step : ty = family ∨ Red inputs ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : Infer inputs b other) (types : family ≠ other → DefEq inputs family other strict)
      (leftNormal : Normal inputs a 2) (rightNormal : Normal inputs b 2)
      (checkedUnit : unitCondition inputs b other)
      (output : DefEqOutput a b strict mode) : StructureStep env ds inputs .unit a b mode

inductive CoreRow (env : Environment) (ds : ProjectionRows.Declarations)
    (facts : Fact → Prop) : Fact → Prop where
  | base {f : Fact} (rule : BaseRow env facts f) : CoreRow env ds facts f
  | structureEq {kind : StructureRows.EqualityKind} {a b : Expr} {mode : Bool}
      (row : StructureStep env ds facts kind a b mode) : CoreRow env ds facts (.defeq a b mode)
  | reduce {kind : ProjectionRows.ReductionKind} {a b : Expr} (row : ProjectionRows.Reduction ds (Red facts) (StringExpansion facts) kind a b) :
      CoreRow env ds facts (.red a b)
  -- rule.rs Rule::typing(true, "proj"), projection_type and conclusion.
  | check_proj (c i : Nat) (x out : Expr)
      (row : ProjectionRows.TypeRow env ds (Check facts) (Infer facts) (Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : CoreRow env ds facts (.check (.proj c i x) out)
  -- rule.rs Rule::typing(false, "proj"), projection_type and conclusion.
  | infer_proj (c i : Nat) (x out : Expr)
      (row : ProjectionRows.TypeRow env ds (Infer facts) (Infer facts) (Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : CoreRow env ds facts (.infer (.proj c i x) out)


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

-- A positive former permits the fast case. Otherwise certify the constructor spine.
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

open VLean.Core.RecursorRows (Row Prefix Public CtorSpine Fire) in
inductive IotaStep (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) :
    IotaKind → Expr → Expr → Prop where
  -- rule.rs Rule::iota("iota"), rule/guard.rs Rule::successor_major(no evidence)
  | red_iota (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red inputs w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : FiringCase s ds inputs w) (closed : closedPair e out) : IotaStep s ds inputs .ordinary e out
  -- rule.rs Rule::iota("iota-succ"), rule/guard.rs Rule::successor_major(with evidence)
  | red_iota_succ (e out safe : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red inputs w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : NatSafe inputs w.reduced safe)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : FiringCase s ds inputs w) (closed : closedPair e out) : IotaStep s ds inputs .succ e out
  -- rule.rs Rule::iota("iota-string"), rule/string.rs Rule::string_major
  | red_iota_string (e out expanded : Expr) (str : String) (w : Row)
      (pre : Prefix s ds e w) (literal : w.major = .strLit str ∨ Red inputs w.major (.strLit str))
      (expansion : StringExpansion inputs str expanded) (step : expanded = w.reduced ∨ Red inputs expanded w.reduced)
      (pub : Public s ds w) (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : FiringCase s ds inputs w) (closed : closedPair e out) : IotaStep s ds inputs .string e out

  -- rule.rs Rule::iota("iota-eta")
  | red_iota_eta (e out eta : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = eta ∨ Red inputs w.major eta) (expansion : (buses ds inputs).etaMajor eta w.reduced)
      (neutral : Stuck inputs eta true) (pub : Public s ds w) (ctor : CtorSpine w)
      (fire : Fire ds w out)
      (data : FiringCase s ds inputs w) (closed : closedPair e out) : IotaStep s ds inputs .eta e out

  -- rule.rs Rule::iota("iota-k"), iota_k
  | red_iota_k (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (pub : Public s ds w) (ctor : CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : Infer inputs w.major ty)
      (step : ty = family ∨ Red inputs ty family) (eq : w.major ≠ w.reduced → DefEq inputs w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : Fire ds w out)
      (checked : kCondition s ds inputs w ty)
      (closed : closedPair e out) : IotaStep s ds inputs .k e out


open VLean.Core.QuotientRows (Row Head Parameters Fire) in
inductive LiftStep (source : Environment) (inputs : Fact → Prop) : Expr → Expr → Prop where
  -- rule/quotient.rs Rule::quotient_reduction(true) for "quot-lift", rule.rs Rule::conclusion
  | red_quot_lift (w : Row) (u v : Level) (e out : Expr) (recHead : Head source w.elim w.recProvider .lift)
      (ctorHead : Head source w.ctor w.ctorProvider .mk) (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters (DefEq inputs) w) (fire : Fire (Red inputs) w (w.first ++ [v]) 5 e out)
      (checked : representativeCondition inputs w u) (closed : closedPair e out) : LiftStep source inputs e out

inductive FullRow (s : Environment) (ds : RecursorRows.Declarations)
    (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : CoreRow s ds.toDeclarations inputs f) : FullRow s ds inputs f
  | iota {k : RecursorRows.IotaKind} {e t : Expr} (row : IotaStep s ds inputs k e t) :
      FullRow s ds inputs (.red e t)
  | lift {e t : Expr} (row : LiftStep s inputs e t) : FullRow s ds inputs (.red e t)
  | ind {e t : Expr} (row : QuotientRows.Induction s (Red inputs) (DefEq inputs) e t) :
      FullRow s ds inputs (.red e t)
  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (buses ds inputs) w flag) :
      FullRow s ds inputs (.stuck w flag)

abbrev Base (s : Environment) := Derivation (BaseRow s)

abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Derivation (FullRow s ds)

-- A witness names the row at the root and supplies derivations for its input facts.
def UsesIota (s : Environment) (ds : RecursorRows.Declarations) (k : IotaKind) (e t : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => IotaStep s ds inputs k e t

def UsesGuard (s : Environment) (ds : RecursorRows.Declarations) (k : RecursorRows.GuardKind)
    (e : Expr) (flag : Bool) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => RecursorRows.GuardAt s ds (Core.Recursive.buses ds inputs) k e flag

-- Select the indicated constructor at the root of a derivation.
def UsesProjection (s : Environment) (ds : RecursorRows.Declarations)
    (kind : ProjectionRows.ReductionKind) (e t : Expr) : Prop :=
  Rooted (FullRow s ds) fun inputs =>
    ProjectionRows.Reduction ds.toDeclarations
      (Red inputs) (StringExpansion inputs) kind e t

def UsesStructure (s : Environment) (ds : RecursorRows.Declarations)
    (kind : StructureRows.EqualityKind) (a b : Expr) (mode : Bool) : Prop :=
  Rooted (FullRow s ds) fun inputs =>
    StructureStep s ds.toDeclarations inputs kind a b mode

def UsesProjectionTyping (s : Environment) (ds : RecursorRows.Declarations) (full : Bool) (c i : Nat) (x out : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs =>
    ProjectionType s ds.toDeclarations (if full then Core.Recursive.Check inputs else Core.Recursive.Infer inputs)
      (Core.Recursive.Infer inputs) (Core.Recursive.Red inputs) c i x out ∧ closedPair (.proj c i x) out

end VLean.Core.Recursive

namespace VLean.Core
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Red (Recursive.Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Check (Recursive.Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Infer (Recursive.Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Recursive.DefEq (Recursive.Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Normal (Recursive.Full s ds)
end VLean.Core
