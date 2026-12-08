import Spec.Rules.Judgments
import Lean.Elab.Tactic

set_option autoImplicit false
namespace VLean.Core.ProjectionRows
open VLean.Core

abbrev TypeCondition := Nat → Nat → Expr → List Level → List Expr → List Expr → Prop

def TypeRowWith (guard : TypeCondition) (env : Environment) (ds : Declarations) (typing infer red : Expr → Expr → Prop)
    (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted : Expr) (k nf q : Nat) (recFlag : Nat) (us : List Level)
    (params indices fields : List Expr), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧ Spine family (.const c us) (params ++ indices) ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    ds.indData c params.length indices.length 1 recFlag ∧ ds.ctorData k params.length nf q ∧
    env.constType k us.length ctorTy q ∧ Result infer red c x family shifted (params ++ fields) params.length out ∧
    guard c i ctorTy us params indices

-- projection_reduction checks the selected field; the full constructor arity is not checked.
abbrev FieldCondition := Nat → Nat → Nat → Nat → List Level → List Expr → Prop

def FieldRowWith (guard : FieldCondition) (ds : Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf j q : Nat) (us : List Level) (args : List Expr), ds.ctorData k np nf q ∧
    i < nf ∧ ds.ctorOf k c j ∧ Spine major (.const k us) args ∧ Get args (np + i) out ∧ guard c j np nf us args

inductive ReductionWith (guard : FieldCondition) (ds : Declarations) (red : Expr → Expr → Prop) (expansion : String → Expr → Prop) :
    ReductionKind → Expr → Expr → Prop where
  -- rule/projection.rs Rule::projection_reduction(false), rule.rs Rule::conclusion
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ red x major)
      (row : FieldRowWith guard ds c i major out) (closed : closedPair (.proj c i x) out) :
      ReductionWith guard ds red expansion .field (.proj c i x) out
  -- rule/projection.rs Rule::projection_reduction(true), rule/string.rs Rule::string_major, rule.rs Rule::conclusion
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (s : String)
      (literal : x = .strLit s ∨ red x (.strLit s)) (expand : expansion s expanded)
      (step : expanded = major ∨ red expanded major) (row : FieldRowWith guard ds c i major out)
      (closed : closedPair (.proj c i x) out) : ReductionWith guard ds red expansion .string (.proj c i x) out

end VLean.Core.ProjectionRows

namespace VLean.Core.RecursorRows
open VLean.Core
-- The old reduction presentation also records the non-guard reads.
structure IotaBuses where
  red : Expr → Expr → Prop
  infer : Expr → Expr → Prop
  eq : Expr → Expr → Bool → Prop
  stuck : Expr → Bool → Prop
  natSafe : Expr → Expr → Prop
  etaMajor : Expr → Expr → Prop
  stringExpansion : String → Expr → Prop

inductive ReductionWith (firing : Row → Prop) (kCheck : Row → Expr → Prop)
    (s : Environment) (ds : Declarations) (buses : IotaBuses) :
    IotaKind → Expr → Expr → Prop where
  -- rule.rs Rule::iota("iota"), rule/guard.rs Rule::successor_major(no evidence)
  | red_iota (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ buses.red w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .ordinary e out
  -- rule.rs Rule::iota("iota-succ"), rule/guard.rs Rule::successor_major(with evidence)
  | red_iota_succ (e out safe : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = w.reduced ∨ buses.red w.major w.reduced) (pub : Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : buses.natSafe w.reduced safe)
      (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .succ e out
  -- rule.rs Rule::iota("iota-string"), rule/string.rs Rule::string_major
  | red_iota_string (e out expanded : Expr) (str : String) (w : Row)
      (pre : Prefix s ds e w) (literal : w.major = .strLit str ∨ buses.red w.major (.strLit str))
      (expansion : buses.stringExpansion str expanded) (step : expanded = w.reduced ∨ buses.red expanded w.reduced)
      (pub : Public s ds w) (ctor : CtorSpine w) (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .string e out

  -- rule.rs Rule::iota("iota-eta")
  | red_iota_eta (e out eta : Expr) (w : Row) (pre : Prefix s ds e w)
      (step : w.major = eta ∨ buses.red w.major eta) (expansion : buses.etaMajor eta w.reduced)
      (neutral : buses.stuck eta true) (pub : Public s ds w) (ctor : CtorSpine w)
      (fire : Fire ds w out)
      (data : firing w) (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .eta e out

  -- rule.rs Rule::iota("iota-k"), iota_k
  | red_iota_k (e out : Expr) (w : Row) (pre : Prefix s ds e w)
      (pub : Public s ds w) (ctor : CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : buses.infer w.major ty)
      (step : ty = family ∨ buses.red ty family) (eq : w.major ≠ w.reduced → buses.eq w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : Fire ds w out)
      (checked : kCheck w ty)
      (closed : closedPair e out) : ReductionWith firing kCheck s ds buses .k e out


end VLean.Core.RecursorRows

namespace VLean.Core.QuotientRows
open VLean.Core
inductive ReductionWith (representative : Row → Level → Prop) (env : Environment)
    (red : Expr → Expr → Prop) (eq : Expr → Expr → Bool → Prop) : QuotPin → Expr → Expr → Prop where
  -- rule/quotient.rs Rule::quotient_reduction(true) for "quot-lift", rule.rs Rule::conclusion
  | red_quot_lift (w : Row) (u v : Level) (e out : Expr) (recHead : Head env w.elim w.recProvider .lift)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w (w.first ++ [v]) 5 e out)
      (checked : representative w u) (closed : closedPair e out) : ReductionWith representative env red eq .lift e out
  -- rule/quotient.rs Rule::quotient_reduction(false) for "quot-ind", rule.rs Rule::conclusion
  | red_quot_ind (w : Row) (e out : Expr) (recHead : Head env w.elim w.recProvider .ind)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first.length = 1)
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w w.first 4 e out)
      (closed : closedPair e out) : ReductionWith representative env red eq .ind e out


end VLean.Core.QuotientRows

namespace VLean.Core.StructureRows
open VLean.Core
open ProjectionRows

inductive EtaMajorWith (arity : Nat → List Level → Prop) (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) : Expr → Expr → Prop where
  -- rule/structure.rs Rule::eta_major
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : Constructor ds b ind k us params fields) (head : Spine family (.const ind us) params)
      (type : infer a ty) (step : ty = family ∨ red ty family)
      (projections : EtaFields eq ind a true fields) (data : EtaData infer red family) (checkedArity : arity ind us) :
      EtaMajorWith arity ds eq infer red a b


end VLean.Core.StructureRows

namespace VLean.Core.StructureRows
open VLean.Core
open ProjectionRows

abbrev HeadCondition := Expr → Nat → List Level → List Expr → Prop

inductive EqualityWith (headCondition : HeadCondition) (unitCondition : Expr → Expr → Prop) (env : Environment) (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) (normal : Expr → Nat → Prop) : EqualityKind → Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("struct"), rule/structure.rs Rule::structure_equality
  | defeq_struct (a b ta tb : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : infer a ta) (rightType : infer b tb) (types : ta ≠ tb → eq ta tb strict)
      (projections : EtaFields eq ind a false fields) (leftNormal : normal a 2) (rightNormal : normal b 2)
      (checkedHead : headCondition ta ind us params)
      (output : DefEqOutput a b strict mode) : EqualityWith headCondition unitCondition env ds eq infer red normal .struct a b mode
  -- rule.rs Rule::equality("unit"), delta_free, defeq_optional, defeq_conclusion
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : infer a ty) (step : ty = family ∨ red ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : infer b other) (types : family ≠ other → eq family other strict)
      (leftNormal : normal a 2) (rightNormal : normal b 2)
      (checkedUnit : unitCondition b other)
      (output : DefEqOutput a b strict mode) : EqualityWith headCondition unitCondition env ds eq infer red normal .unit a b mode

end VLean.Core.StructureRows

namespace VLean.Core.Recursive
open VLean.Core


open Arithmetic Primitive

-- Premises shared by the literal and binder rule schemas.
structure BaseConditions where
  packing : Environment → Prop
  natural : Environment → Prop
  string : Environment → Prop
  lam : (Fact → Prop) → Expr → Expr → Bool → Prop
  eta : (Fact → Prop) → Expr → Expr → Expr → Nat → Bool → Prop

def basePremises : VLean.Core.Recursive.BaseConditions where
  -- the zero constructor is already present when the kernel packs a successor literal.
  packing s := NatCtorSlot s false
  -- literal typing uses the two previously installed natural constructors.
  natural := NatSlots
  -- literal typing uses the installed heads of the string expansion.
  string := StringSlots
  lam := fun inputs left right _ => ∃ u v comparisonMode,
    -- the opened bodies of a well-typed lambda comparison have types.
    (left ≠ right → Core.Recursive.Check inputs left u) ∧
    -- both bodies are typed in the context extended by the shared variable.
    (left ≠ right → Core.Recursive.Check inputs right v) ∧
    -- homogeneous body types compare in an independently chosen mode.
    (left ≠ right → u ≠ v → Core.Recursive.DefEq inputs u v comparisonMode)
  eta := fun inputs body codomain domain d _ => ∃ u expected comparisonMode,
    -- the opened body of a well-typed lambda has a type.
    Core.Recursive.Check inputs body u ∧
    -- applying the function to the fresh variable instantiates its codomain.
    Inst codomain [.fvar d domain] 0 expected ∧
    -- the opened body type converts to the application type in an independently chosen mode.
    (u ≠ expected → Core.Recursive.DefEq inputs u expected comparisonMode)

open Arithmetic Primitive

inductive BaseRowSchema (env : Environment) (conditions : BaseConditions) (facts : Fact → Prop) : Fact → Prop where
  -- rule.rs Rule::reduction("beta"), singleton, inst, conclusion
  | red_beta (a b x out : Expr) (openBody : Inst b [x] 0 out)
      (output : closedPair (.app (.lam a b) x) out) :
      BaseRowSchema env conditions facts (.red (.app (.lam a b) x) out)
  -- rule.rs Rule::reduction("zeta"), singleton, inst, conclusion
  | red_zeta (a v b out : Expr) (openBody : Inst b [v] 0 out)
      (output : closedPair (.letE a v b) out) :
      BaseRowSchema env conditions facts (.red (.letE a v b) out)
  -- rule.rs Rule::reduction("delta"), const_args, premise, conclusion
  | red_delta (c n provider : Nat) (us : List Level) (v t out : Expr)
      (arity : us.length = n) (classZero : env.natOpClass c = 0)
      (elim : env.eliminator c = false) (value : env.constValue c v provider)
      (typeFact : env.constType c n t provider) (instantiate : LInstS v us out)
      (output : closedPair (.const c us) out) :
      BaseRowSchema env conditions facts (.red (.const c us) out)
  -- rule.rs Rule::reduction("app"), premise, conclusion
  | red_app (f f' a : Expr) (step : Red facts f f')
      (output : closedPair (.app f a) (.app f' a)) :
      BaseRowSchema env conditions facts (.red (.app f a) (.app f' a))
  -- rule.rs Rule::reduction("trans"), premise, conclusion
  | red_trans (e mid out : Expr) (first : Red facts e mid) (second : Red facts mid out)
      (output : closedPair e out) :
      BaseRowSchema env conditions facts (.red e out)

  -- rule/natural.rs Rule::natural_constructor("nat-zero")
  | red_nat_zero (x : Literal) (c p : Nat) (t : Expr) (empty : x.digits.length = 0)
      (address : env.natCtorAddress c = some false) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.const c [])) :
      BaseRowSchema env conditions facts (.red x.expr (.const c []))
  -- rule/natural.rs Rule::natural_constructor("nat-succ")
  | red_nat_succ (x pred one : Literal) (c p : Nat) (t : Expr)
      (bounded : natBounded (decode x.digits)) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.app (.const c []) pred.expr)) :
      BaseRowSchema env conditions facts (.red x.expr (.app (.const c []) pred.expr))
  -- rule/natural.rs Rule::natural_constructor("nat-succ-lit")
  | red_nat_succ_lit (x pred one : Literal) (c p : Nat) (t a wa : Expr)
      (bounded : natBounded (decode x.digits)) (argPresent : Bool)
      (arg : argPresent = true → Red facts a wa) (argSame : argPresent = false → a = wa)
      (litPresent : Bool) (literal : litPresent = true → Red facts pred.expr wa)
      (litSame : litPresent = false → pred.expr = wa) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (support : conditions.packing env)
      (output : closedPair (.app (.const c []) a) x.expr) :
      BaseRowSchema env conditions facts (.red (.app (.const c []) a) x.expr)

  -- rule/natural.rs Rule::natural_reduction("nat-add")
  | red_nat_add (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 1) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum x y v)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-sub")
  | red_nat_sub (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum y v x)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-sub-trunc")
  | red_nat_sub_trunc (c p : Nat) (t a b wa wb : Expr) (x y v gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : v.digits.length = 0) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-beq-true")
  | red_nat_beq_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (same : x.expr = y.expr)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.const resultSlot []))
  -- rule/natural.rs Rule::natural_reduction("nat-beq-less")
  | red_nat_beq_less (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.const resultSlot []))
  -- rule/natural.rs Rule::natural_reduction("nat-beq-greater")
  | red_nat_beq_greater (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.const resultSlot []))
  -- rule/natural.rs Rule::natural_reduction("nat-ble-true")
  | red_nat_ble_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.const resultSlot []))
  -- rule/natural.rs Rule::natural_reduction("nat-ble-false")
  | red_nat_ble_false (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.const resultSlot []))

  -- rule/natural.rs Rule::natural_reduction("nat-mul")
  | red_nat_mul (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 3) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (product : NatProduct x.digits y.digits v.digits)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-div-zero")
  | red_nat_div_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-mod-zero")
  | red_nat_mod_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-div")
  | red_nat_div (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = q.expr)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-mod")
  | red_nat_mod (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = rem.expr)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- In both gcd rows fx, fy, w and productB denote the circuit fields x, y, v and vb.
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-left")
  | red_nat_gcd_left (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum productB v ua)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-right")
  | red_nat_gcd_right (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum ua v productB)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)

  -- rule/natural.rs Rule::natural_reduction("nat-land")
  | red_nat_land (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 10) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 0
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-lor")
  | red_nat_lor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 11) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 1
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-xor")
  | red_nat_xor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 12) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 2
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-pow") and rule/power.rs Rule::power_reduction
  | red_nat_pow (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (size : PowerSize x (digit y.digits 0) (digit y.digits 1))
      (power : NatPower x.digits (digit y.digits 0) (digit y.digits 1) v.digits)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-pow-base") and rule/power.rs Rule::power_reduction
  | red_nat_pow_base (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (shortBase : x.digits.length ≤ 1) (smallBase : digit x.digits 0 ≤ 1)
      (atZero : y.digits.length = 0 → v.digits.length = 1 ∧ digit v.digits 0 = 1)
      (atPositive : y.digits.length ≠ 0 → v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : x.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (bl bh : Nat) (zero : v.digits.length = 0)
      (count : ShiftCount x.digits.length 0 bl bh)
      (high : y.digits.length < 3 → bh ≤ digit y.digits 1)
      (low : y.digits.length < 3 → bh = digit y.digits 1 → bl ≤ digit y.digits 0)
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (words : x.words ≤ base) (wordShift : q < 2 ^ 26)
      (size : x.words * 8 + q * 3 + (if 7 < s then 1 else 0) +
        (if 15 < s then 1 else 0) + 1 ≤ base * 8) (fits : v.digits.length ≤ x.digits.length + q + 1)
      (shift : NatShift x.digits v.digits q s false (x.digits.length + q + 1))
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red facts) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red facts) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (inside : q < x.digits.length) (fits : v.digits.length ≤ x.digits.length - q)
      (shift : NatShift x.digits v.digits q s true (x.digits.length - q))
      (output : closedPair (app₂ c a b) v.expr) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) v.expr)

  -- rule/guard.rs Rule::delta_nat(false) for "delta-nat-left", Rule::primitive_value
  | red_delta_nat_left (c p : Nat) (v t a b w : Expr) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red facts a w)
      (firstSame : firstPresent = false → a = w) (halt : Stuck facts w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.app (.app v a) b))
  -- rule/guard.rs Rule::delta_nat(true) for "delta-nat-right", Rule::primitive_value
  | red_delta_nat_right (c p : Nat) (v t a b w wa : Expr) (x : Literal) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red facts a wa)
      (firstSame : firstPresent = false → a = wa) (literalPresent : Bool) (literal : literalPresent = true → Red facts x.expr wa)
      (literalSame : literalPresent = false → x.expr = wa)
      (secondPresent : Bool) (second : secondPresent = true → Red facts b w)
      (secondSame : secondPresent = false → b = w) (halt : Stuck facts w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      BaseRowSchema env conditions facts (.red (app₂ c a b) (.app (.app v a) b))
  -- rule/guard.rs Rule::stuck("fvar")
  | stuck_fvar (w ty : Expr) (level : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.fvar level ty) args) :
      BaseRowSchema env conditions facts (.stuck w true)
  -- rule/guard.rs Rule::stuck("const")
  | stuck_const (w : Expr) (c : Nat) (us : List Level) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.const c us) args)
      (kind : env.kind c = .axiomSlot ∨ env.kind c = .opaqueSlot) :
      BaseRowSchema env conditions facts (.stuck w true)

  -- rule/guard.rs Rule::stuck("proj")
  | stuck_proj (w x reduced : Expr) (c i : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.proj c i x) args) (present : Bool)
      (step : present = true → Red facts x reduced) (same : present = false → x = reduced)
      (neutral : Stuck facts reduced true) :
      BaseRowSchema env conditions facts (.stuck w true)

  -- rule/guard.rs Rule::stuck("quot")
  | stuck_quot (w major m : Expr) (c : Nat) (us : List Level) (args preArgs tail : List Expr)
      (lift neutral : Bool) (closed : w.lbr = 0) (spine : Spine w (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (length : preArgs.length = 4 + lift.toNat) (split : args = (preArgs ++ [major]) ++ tail)
      (present : Bool)
      (step : present = true → Red facts major m) (same : present = false → major = m) (stuck : Stuck facts m neutral) :
      BaseRowSchema env conditions facts (.stuck w true)

  -- rule/guard.rs Rule::stuck("succ")
  | stuck_succ (c : Nat) (v w : Expr) (inner : Bool) (closed : (Expr.app (.const c []) v).lbr = 0)
      (succClass : env.natOpClass c = 15) (elim : env.eliminator c = false)
      (present : Bool) (step : present = true → Red facts v w)
      (same : present = false → v = w) (halt : Stuck facts w inner) :
      BaseRowSchema env conditions facts (.stuck (.app (.const c []) v) false)
  -- rule/guard.rs Rule::normal("shape")
  | normal_shape (e : Expr) (l : Nat) (mode : l = 1 ∨ l = 2)
      (shape : Shape env e) :
      BaseRowSchema env conditions facts (.normal e l)
  -- rule/guard.rs Rule::normal("stuck")
  | normal_stuck (e : Expr) (l : Nat) (neutral : Bool) (mode : l = 1 ∨ l = 2)
      (stuck : Stuck facts e neutral) :
      BaseRowSchema env conditions facts (.normal e l)

  -- rule/guard.rs Rule::normal("proj") fixes the cheap projection mode to one.
  | normal_proj (e x xHead : Expr) (c i : Nat) (args xArgs : List Expr)
      (head : Spine e (.proj c i x) args) (inner : Normal facts x 1)
      (target : Spine x xHead xArgs) (allowed : cheapProjHead env xHead) :
      BaseRowSchema env conditions facts (.normal e 1)

  -- rule/guard.rs Rule::normal("partial-rec"): before the major premise
  | normal_partial_rec (e : Expr) (l r np ni p : Nat) (us : List Level) (args : List Expr)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const r us) args)
      (recursor : env.kind r = .recursorSlot) (publicSlot : env.slotPrivate r = false)
      (data : env.recData r np ni p) (partialSpine : args.length ≤ np + ni) :
      BaseRowSchema env conditions facts (.normal e l)

  -- rule/guard.rs Rule::normal("partial-quot")
  | normal_partial_quot (e : Expr) (l c : Nat) (us : List Level) (args : List Expr) (lift : Bool)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (partialSpine : args.length ≤ 4 + lift.toNat) :
      BaseRowSchema env conditions facts (.normal e l)
  -- rule/guard.rs Rule::nat_safe(false)
  | nat_safe_red (e w : Expr) (step : Red facts e w)
      (closed : closedPair e w) :
      BaseRowSchema env conditions facts (.natSafe e w)
  -- rule/guard.rs Rule::nat_safe(true)
  | nat_safe_stuck (head w : Expr) (neutral : Stuck facts (.app head w) false)
      (closed : closedPair (.app head w) w) :
      BaseRowSchema env conditions facts (.natSafe (.app head w) w)
  -- rule.rs Rule::typing(true, "string"), literal.rs literal_hash, Rule::conclusion
  | check_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (support : conditions.string env)
      (output : closedPair (.strLit s) (.const c [])) :
      BaseRowSchema env conditions facts (.check (.strLit s) (.const c []))
  -- rule.rs Rule::typing(true, "nat"), literal.rs literal_hash, Rule::conclusion
  | check_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (support : conditions.natural env)
      (output : closedPair (.natLit n) (.const c [])) :
      BaseRowSchema env conditions facts (.check (.natLit n) (.const c []))
  -- rule.rs Rule::typing(true, "fvar"), Rule::conclusion
  | check_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) :
      BaseRowSchema env conditions facts (.check (.fvar d a) a)
  -- rule.rs Rule::typing(true, "sort"), Rule::conclusion
  | check_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      :
      BaseRowSchema env conditions facts (.check (.sort u) (.sort (.succ u)))
  -- rule.rs Rule::typing(true, "const"), Rule::conclusion
  | check_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) :
      BaseRowSchema env conditions facts (.check (.const c us) out)
  -- rule.rs Rule::typing(true, "app"), Rule::conclusion
  | check_app (f x ft a b a' out : Expr) (function : Check facts f ft)
      (toPi : ft = .pi a b ∨ Red facts ft (.pi a b)) (argument : Check facts x a')
      (domain : a' ≠ a → DefEq facts a' a true) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) :
      BaseRowSchema env conditions facts (.check (.app f x) out)
  -- rule.rs Rule::typing(true, "app-open"), Rule::conclusion
  | check_app_open (f x ft a b a' out : Expr) (function : Check facts f ft)
      (toPi : ft = .pi a b ∨ Red facts ft (.pi a b)) (argument : Check facts x a')
      (domain : a' ≠ a → DefEq facts a' a false) (guard : notEager env x)
      (instantiate : Inst b [x] 0 out) (output : closedPair (.app f x) out) :
      BaseRowSchema env conditions facts (.check (.app f x) out)
  -- rule.rs Rule::typing(true, "lam"), Rule::conclusion
  | check_lam (a b opened bodyType resultBody s : Expr) (d : Nat) (u : Level)
      (fresh : (Expr.lam a b).fvb ≤ d) (openBody : Inst b [.fvar d a] 0 opened)
      (domain : Check facts a s) (toSort : s = .sort u ∨ Red facts s (.sort u))
      (body : Check facts opened bodyType) (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody)
      (bound : resultBody.fvb ≤ d) (output : closedPair (.lam a b) (.pi a resultBody))
      :
      BaseRowSchema env conditions facts (.check (.lam a b) (.pi a resultBody))
  -- rule.rs Rule::typing(true, "pi"), Rule::conclusion
  | check_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Check facts a s)
      (domainSort : s = .sort u ∨ Red facts s (.sort u)) (body : Check facts opened t)
      (bodySort : t = .sort v ∨ Red facts t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) :
      BaseRowSchema env conditions facts (.check (.pi a b) (.sort uv))
  -- rule.rs Rule::typing(true, "let"), Rule::conclusion
  | check_let (a v b opened t s vt : Expr) (u : Level) (openBody : Inst b [v] 0 opened)
      (domain : Check facts a s) (toSort : s = .sort u ∨ Red facts s (.sort u)) (value : Check facts v vt)
      (sameType : vt ≠ a → DefEq facts vt a false) (body : Check facts opened t)
      (output : closedPair (.letE a v b) t) :
      BaseRowSchema env conditions facts (.check (.letE a v b) t)
  -- rule.rs Rule::typing(false, "string"), literal.rs literal_hash, Rule::conclusion
  | infer_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (support : conditions.string env)
      (output : closedPair (.strLit s) (.const c [])) :
      BaseRowSchema env conditions facts (.infer (.strLit s) (.const c []))
  -- rule.rs Rule::typing(false, "nat"), literal.rs literal_hash, Rule::conclusion
  | infer_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (support : conditions.natural env)
      (output : closedPair (.natLit n) (.const c [])) :
      BaseRowSchema env conditions facts (.infer (.natLit n) (.const c []))
  -- rule.rs Rule::typing(false, "fvar"), Rule::conclusion
  | infer_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) :
      BaseRowSchema env conditions facts (.infer (.fvar d a) a)
  -- rule.rs Rule::typing(false, "sort"), Rule::conclusion
  | infer_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      :
      BaseRowSchema env conditions facts (.infer (.sort u) (.sort (.succ u)))
  -- rule.rs Rule::typing(false, "const"), Rule::conclusion
  | infer_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) :
      BaseRowSchema env conditions facts (.infer (.const c us) out)
  -- rule.rs Rule::typing(false, "app"), Rule::conclusion
  | infer_app (f x ft a b out : Expr) (function : Infer facts f ft)
      (toPi : ft = .pi a b ∨ Red facts ft (.pi a b)) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) :
      BaseRowSchema env conditions facts (.infer (.app f x) out)
  -- rule.rs Rule::typing(false, "lam"), Rule::conclusion
  | infer_lam (a b opened bodyType resultBody : Expr) (d : Nat) (fresh : (Expr.lam a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (body : Infer facts opened bodyType)
      (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody) (bound : resultBody.fvb ≤ d)
      (output : closedPair (.lam a b) (.pi a resultBody)) :
      BaseRowSchema env conditions facts (.infer (.lam a b) (.pi a resultBody))
  -- rule.rs Rule::typing(false, "pi"), Rule::conclusion
  | infer_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Infer facts a s)
      (domainSort : s = .sort u ∨ Red facts s (.sort u)) (body : Infer facts opened t)
      (bodySort : t = .sort v ∨ Red facts t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) :
      BaseRowSchema env conditions facts (.infer (.pi a b) (.sort uv))
  -- rule.rs Rule::typing(false, "let"), Rule::conclusion
  | infer_let (a v b opened t : Expr) (openBody : Inst b [v] 0 opened) (body : Infer facts opened t)
      (output : closedPair (.letE a v b) t) :
      BaseRowSchema env conditions facts (.infer (.letE a v b) t)
  -- rule.rs Rule::typing(false, "check"), Rule::conclusion
  | infer_check (e t : Expr) (checked : Check facts e t) (output : closedPair e t) :
      BaseRowSchema env conditions facts (.infer e t)
  -- rule/guard.rs Rule::delta_open, primitive_value and other_side.
  | defeq_delta_nat (c p : Nat) (v t a b full safeB : Expr) (args : List Expr) (strict mode : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (spine : args.foldl Expr.app (.const c []) = a) (arity : args.length ≤ 2)
      (rest : args.foldl Expr.app v ≠ b → DefEq facts (args.foldl Expr.app v) b strict)
      (reduce : b = full ∨ Red facts b full)
      (openPair : args.length = 2 → ¬(a.fvb = 0 ∧ full.fvb = 0))
      (lazy : args.length = 2 → strict = false)
      (safety : safePremise (NatSafe facts) full safeB (primitiveClass env full ≠ 0 ∧
        ((a.fvb = 0 ∧ full.fvb = 0) ∨ strict = true)))
      (guard : primitiveClass env full = 0 → Normal facts full 2)
      (output : DefEqOutput a b strict mode) :
      BaseRowSchema env conditions facts (.defeq a b mode)

  -- rule.rs Rule::equality("proj"), defeq_optional, defeq_conclusion
  | defeq_proj (c i : Nat) (x y : Expr) (strict mode : Bool)
      (targets : x ≠ y → DefEq facts x y strict)
      (normalLeft : Normal facts (.proj c i x) 1) (normalRight : Normal facts (.proj c i y) 1)
      (output : DefEqOutput (.proj c i x) (.proj c i y) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.proj c i x) (.proj c i y) mode)
  -- rule/string.rs Rule::string_defeq: the right head is String.ofList at no levels.
  | defeq_string (s : String) (c provider : Nat) (arg expanded normalized : Expr) (strict mode : Bool)
      (expansion : StringExpansion facts s expanded) (head : stringConstant env c .ofList 0 provider)
      (step : expanded = normalized ∨ Red facts expanded normalized)
      (tail : normalized ≠ .app (.const c []) arg → DefEq facts normalized (.app (.const c []) arg) strict)
      (output : DefEqOutput (.strLit s) (.app (.const c []) arg) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.strLit s) (.app (.const c []) arg) mode)
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq facts b a strict)
      (output : DefEqOutput a b strict mode) :
      BaseRowSchema env conditions facts (.defeq a b mode)
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : Red facts a a')
      (tail : present = true → DefEq facts a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → Shape env b)
      (output : DefEqOutput a b strict mode) :
      BaseRowSchema env conditions facts (.defeq a b mode)
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : Red facts a a')
      (tail : present = true → DefEq facts a' b strict)
      (atEnd : present = false → a' = b)
      (terminalProof : proof = true → present = false)
      (unusedFull : ¬(present = false ∧ proof = false) → full = b)
      (toFull : b = full ∨ Red facts b full)
      (safety : safePremise (NatSafe facts) full safe
        (present = false ∧ proof = false ∧ primitiveClass env full ≠ 0 ∧
          ¬(primitiveClass env full = 15 ∧ positiveLiteral a) ∧
          (strict = true ∨ full.fvb = 0)))
      (fullNormal : present = false ∧ proof = false ∧ primitiveClass env full = 0 →
        Normal facts full 2)
      (proofNormal : proof = true → Normal facts b 1)
      (proofType : proof = true → Infer facts b p)
      (typeSort : proof = true → Infer facts p s)
      (unusedSort : proof = false → s = sortL)
      (toSort : s = sortL ∨ Red facts s sortL)
      (sortNode : proof = true → sortL = .sort l)
      (propLevel : proof = true → l = .zero)
      (output : DefEqOutput a b strict mode) :
      BaseRowSchema env conditions facts (.defeq a b mode)
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq facts f g strict)
      (arguments : x ≠ y → DefEq facts x y strict)
      (leftShape : Shape env (.app f x)) (rightShape : Shape env (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.app f x) (.app g y) mode)
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq facts f g strict)
      (arguments : x ≠ y → DefEq facts x y strict)
      (sides : congruenceSides env (NatSafe facts) (Normal facts) (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.app f x) (.app g y) mode)
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq facts a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq facts s' t' strict)
      (binder : conditions.lam facts s' t' strict)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.lam a s) (.lam a' t) mode)
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq facts a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq facts s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.pi a s) (.pi a' t) mode)
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : LNorm u n) (rightNorm : LNorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.sort u) (.sort v) mode)
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.isDefOrThm c = true → us = vs)
      (levels : LevelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      BaseRowSchema env conditions facts (.defeq (.const c us) (.const c vs) mode)
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : Spine f head args) (headGuard : deltaFreeHead env head)
      (nonLambda : f.isLam = false)
      (typeOf : Infer facts f ty) (toPi : ty = .pi a' b ∨ Red facts ty (.pi a' b))
      (domains : a ≠ a' → DefEq facts a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq facts s' (.app f (.fvar d a)) strict)
      (binder : conditions.eta facts s' b a d strict)
      (normalRight : Normal facts f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      BaseRowSchema env conditions facts (.defeq (.lam a s) f mode)
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : Infer facts a p) (typeOfType : Infer facts p s)
      (toSort : s = .sort l ∨ Red facts s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : Infer facts b q)
      (types : p ≠ q → DefEq facts p q strict)
      (normalLeft : Normal facts a 1) (normalRight : Normal facts b 1)
      (output : DefEqOutput a b strict mode) :
      BaseRowSchema env conditions facts (.defeq a b mode)
  -- rule/string.rs Rule::string_rule("expand"), string_constant, Rule::conclusion
  | string_expand (s : String) (list type : Expr) (c provider : Nat)
      (characters : StringList env s 0 list) (head : stringConstant env c .ofList 0 provider)
      (literal : Check facts (.strLit s) type) :
      BaseRowSchema env conditions facts (.expansion s (.app (.const c []) list))

-- Cursor and Result obtain Infer and Red from the very same recursive input bus.
structure CoreConditions where
  base : BaseConditions
  field : ProjectionRows.FieldCondition
  projection : ProjectionRows.TypeCondition
  structureHead : StructureRows.HeadCondition
  unit : Expr → Expr → Prop

inductive RowWith (conditions : CoreConditions) (env : Environment) (ds : ProjectionRows.Declarations)
    (facts : Fact → Prop) : Fact → Prop where
  | base {f : Fact} (rule : BaseRowSchema env conditions.base facts f) : RowWith conditions env ds facts f
  | structureEq {kind : StructureRows.EqualityKind} {a b : Expr} {mode : Bool}
      (row : StructureRows.EqualityWith conditions.structureHead conditions.unit env ds
        (DefEq facts) (Infer facts) (Red facts) (Normal facts) kind a b mode) : RowWith conditions env ds facts (.defeq a b mode)
  | reduce {kind : ProjectionRows.ReductionKind} {a b : Expr} (row : ProjectionRows.ReductionWith conditions.field ds (Red facts) (StringExpansion facts) kind a b) :
      RowWith conditions env ds facts (.red a b)
  -- rule.rs Rule::typing(true, "proj"), projection_type and conclusion.
  | check_proj (c i : Nat) (x out : Expr)
      (row : ProjectionRows.TypeRowWith conditions.projection env ds (Check facts) (Infer facts) (Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : RowWith conditions env ds facts (.check (.proj c i x) out)
  -- rule.rs Rule::typing(false, "proj"), projection_type and conclusion.
  | infer_proj (c i : Nat) (x out : Expr)
      (row : ProjectionRows.TypeRowWith conditions.projection env ds (Infer facts) (Infer facts) (Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : RowWith conditions env ds facts (.infer (.proj c i x) out)

structure FullConditions where
  core : CoreConditions
  etaArity : Nat → List Level → Prop
  firing : RecursorRows.Row → Prop
  kCheck : RecursorRows.Row → Expr → Prop
  representative : QuotientRows.Row → Level → Prop

-- the fabricated constructor uses the universe arity of the structure family.
-- rule/structure.rs::Rule::eta_major, eta-major.
def etaArity (ds : ProjectionRows.Declarations) (c : Nat) (us : List Level) : Prop :=
  us.length = ds.universeCount c

def iotaBuses (ds : RecursorRows.Declarations) (inputs : Fact → Prop) (arity : Nat → List Level → Prop) :
    RecursorRows.IotaBuses :=
  ⟨Red inputs,Infer inputs,DefEq inputs,Stuck inputs,NatSafe inputs,
    StructureRows.EtaMajorWith arity ds.toDeclarations (DefEq inputs) (Infer inputs) (Red inputs),StringExpansion inputs⟩

inductive FullRowWith (conditions : FullConditions) (s : Environment) (ds : RecursorRows.Declarations)
    (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : RowWith conditions.core s ds.toDeclarations inputs f) :
      FullRowWith conditions s ds inputs f
  | iota {k : RecursorRows.IotaKind} {e t : Expr}
      (row : RecursorRows.ReductionWith conditions.firing conditions.kCheck s ds (iotaBuses ds inputs conditions.etaArity) k e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | lift {e t : Expr} (row : QuotientRows.ReductionWith conditions.representative s (Red inputs) (DefEq inputs) .lift e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | ind {e t : Expr} (row : QuotientRows.ReductionWith (fun _ _ => True) s (Red inputs) (DefEq inputs) .ind e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (buses inputs) w flag) :
      FullRowWith conditions s ds inputs (.stuck w flag)


open Lean Elab Tactic in
local elab "concreteConstructor" : tactic => do
  let ctor := mkIdent (``BaseRow |>.str (← getMainTag).getString!)
  evalTactic (← `(tactic| apply $ctor:ident))

theorem concreteBaseRow {s : Environment} {facts : Fact → Prop} {f : Fact}
    (row : BaseRowSchema s basePremises facts f) : BaseRow s facts f := by
  cases row <;> concreteConstructor <;> assumption

def corePremises (s : Environment) (ds : ProjectionRows.Declarations) (inputs : Fact → Prop) : CoreConditions :=
  ⟨basePremises, projectionFieldCondition ds, projectionTypeCondition s (Infer inputs) (Red inputs),
    structureHeadCondition ds inputs, unitCondition inputs⟩

def fullPremises (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : FullConditions :=
  ⟨corePremises s ds.toDeclarations inputs, etaArity ds.toDeclarations, FiringCase s ds inputs,
    kCondition s ds inputs, representativeCondition inputs⟩

open Lean Elab Tactic Meta in
local elab "schemaConstructor" : tactic => withMainContext do
  let target ← whnf (← getMainTarget)
  let .const relation _ := target.getAppFn | throwError "expected a row"
  let ctor := mkIdent (relation.str (← getMainTag).getString!)
  evalTactic (← `(tactic| apply $ctor:ident))

theorem schemaBaseRow {s : Environment} {inputs : Fact → Prop} {f : Fact}
    (row : BaseRow s inputs f) : BaseRowSchema s basePremises inputs f := by
  cases row <;> schemaConstructor <;> assumption

theorem concreteCoreRow {s : Environment} {ds : ProjectionRows.Declarations} {inputs : Fact → Prop} {f : Fact}
    (row : RowWith (corePremises s ds inputs) s ds inputs f) : CoreRow s ds inputs f := by
  cases row with
  | base h => exact .base (concreteBaseRow h)
  | @structureEq kind a b mode h => refine CoreRow.structureEq (kind := kind) ?_; cases h <;> schemaConstructor <;> assumption
  | @reduce kind a b h => refine CoreRow.reduce (kind := kind) ?_; cases h <;> schemaConstructor <;> assumption
  | check_proj => apply CoreRow.check_proj <;> assumption
  | infer_proj => apply CoreRow.infer_proj <;> assumption

theorem schemaCoreRow {s : Environment} {ds : ProjectionRows.Declarations} {inputs : Fact → Prop} {f : Fact}
    (row : CoreRow s ds inputs f) : RowWith (corePremises s ds inputs) s ds inputs f := by
  cases row with
  | base h => exact .base (schemaBaseRow h)
  | @structureEq kind a b mode h => refine RowWith.structureEq (kind := kind) ?_; cases h <;> schemaConstructor <;> assumption
  | @reduce kind a b h => refine RowWith.reduce (kind := kind) ?_; cases h <;> schemaConstructor <;> assumption
  | check_proj => apply RowWith.check_proj <;> assumption
  | infer_proj => apply RowWith.infer_proj <;> assumption

theorem concreteEta {ds : RecursorRows.Declarations} {inputs : Fact → Prop} {a b : Expr}
    (h : (iotaBuses ds inputs (etaArity ds.toDeclarations)).etaMajor a b) :
    StructureRows.EtaExpansion ds.toDeclarations (DefEq inputs) (Infer inputs) (Red inputs) a b := by
  cases h
  apply StructureRows.EtaExpansion.eta_major <;> assumption

theorem schemaEta {ds : RecursorRows.Declarations} {inputs : Fact → Prop} {a b : Expr}
    (h : StructureRows.EtaExpansion ds.toDeclarations (DefEq inputs) (Infer inputs) (Red inputs) a b) :
    (iotaBuses ds inputs (etaArity ds.toDeclarations)).etaMajor a b := by
  cases h
  apply StructureRows.EtaMajorWith.eta_major <;> assumption

theorem concreteFullRow {s : Environment} {ds : RecursorRows.Declarations} {inputs : Fact → Prop} {f : Fact}
    (row : FullRowWith (fullPremises s ds inputs) s ds inputs f) : FullRow s ds inputs f := by
  cases row with
  | core h => exact .core (concreteCoreRow h)
  | @iota kind e out h =>
    refine FullRow.iota (branch := kind) ?_
    cases h <;> schemaConstructor <;> first | assumption | (apply concreteEta; assumption)
  | lift h => apply FullRow.lift; cases h; apply LiftStep.red_quot_lift <;> assumption
  | ind h => apply FullRow.ind; cases h; apply QuotientRows.Induction.red_quot_ind <;> assumption
  | guard h => exact .guard h

theorem schemaFullRow {s : Environment} {ds : RecursorRows.Declarations} {inputs : Fact → Prop} {f : Fact}
    (row : FullRow s ds inputs f) : FullRowWith (fullPremises s ds inputs) s ds inputs f := by
  cases row with
  | core h => exact .core (schemaCoreRow h)
  | @iota kind e out h =>
    refine FullRowWith.iota (k := kind) ?_
    cases h <;> schemaConstructor <;> first | assumption | (apply schemaEta; assumption)
  | lift h => apply FullRowWith.lift; cases h; apply QuotientRows.ReductionWith.red_quot_lift <;> assumption
  | ind h => apply FullRowWith.ind; cases h; apply QuotientRows.ReductionWith.red_quot_ind <;> assumption
  | guard h => exact .guard h

theorem Derivation.mapRows {a b : (Fact → Prop) → Fact → Prop} {f : Fact}
    (tree : Derivation a f) (map : ∀ {i q}, a i q → b i q) : Derivation b f := by
  induction tree with
  | step inputs row premises ih => exact .step inputs (map row) ih

def transcribedBase : BaseConditions where
  packing _ := True
  natural _ := True
  string _ := True
  lam := fun _ _ _ _ => True
  eta := fun _ _ _ _ _ _ => True

def transcribedCore : CoreConditions :=
  { base := transcribedBase, field := fun _ _ _ _ _ _ => True, projection := fun _ _ _ _ _ _ => True,
    structureHead := fun _ _ _ _ => True, unit := fun _ _ => True }

def transcribedFull : FullConditions where
  core := transcribedCore
  etaArity _ _ := True
  firing _ := True
  kCheck _ _ := True
  representative _ _ := True

end VLean.Core.Recursive

namespace VLean.Core.Erased
open VLean.Core
abbrev Base (s : Environment) := Recursive.Derivation (Recursive.BaseRowSchema s Recursive.transcribedBase)
abbrev FullRow := Recursive.FullRowWith Recursive.transcribedFull
abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Derivation (FullRow s ds)
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Red (Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Check (Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Infer (Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Recursive.DefEq (Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Normal (Full s ds)
abbrev NatSafe (s : Environment) (ds : RecursorRows.Declarations) := Recursive.NatSafe (Full s ds)
end VLean.Core.Erased

namespace VLean.Core.RecursorRows
abbrev ReductionAt := ReductionWith (fun _ => True) (fun _ _ => True)
end VLean.Core.RecursorRows

namespace VLean.Core.StructureRows
abbrev EtaMajor := EtaMajorWith (fun _ _ => True)
end VLean.Core.StructureRows

namespace VLean.Core.QuotientRows
abbrev Reduction := ReductionWith (fun _ _ => True)

theorem toInduction {s : Environment} {red : Expr → Expr → Prop} {eq : Expr → Expr → Bool → Prop}
    {e out : Expr} (h : Reduction s red eq .ind e out) : Induction s red eq e out := by
  cases h
  apply Induction.red_quot_ind <;> assumption

theorem eraseInd {s : Environment} {red : Expr → Expr → Prop} {eq : Expr → Expr → Bool → Prop}
    {e out : Expr} (h : Induction s red eq e out) : Reduction s red eq .ind e out := by
  cases h
  apply ReductionWith.red_quot_ind <;> assumption
end VLean.Core.QuotientRows
