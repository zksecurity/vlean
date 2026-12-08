/-
Literal-aware resolution and annotation readings for the planned public
nested rule. Rust still checks the private mutual block. Annotation roles
are the already authenticated arities supplied by the preceding history;
they do not consult the proof's internal names.
-/
import Spec.Rules.Families.NestedPublicInference

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

inductive ResolvesAt (source : Environment) (view : ConLeche.Env) : ConLeche.Expr → Prop where
  | sort (u : ConLeche.Level) : ResolvesAt source view (.sort u)
  | bvar (i : Nat) : ResolvesAt source view (.bvar i)
  | const (c : ConLeche.Name) (us : List ConLeche.Level) (ci : ConLeche.ConstantInfo)
      (stored : view.find? c = some ci) : ResolvesAt source view (.const c us)
  | app {a b : ConLeche.Expr} (fn : ResolvesAt source view a) (arg : ResolvesAt source view b) :
      ResolvesAt source view (.app a b)
  | pi {a b : ConLeche.Expr} (domain : ResolvesAt source view a) (body : ResolvesAt source view b) :
      ResolvesAt source view (.forallE a b)
  | lam {a b : ConLeche.Expr} (domain : ResolvesAt source view a) (body : ResolvesAt source view b) :
      ResolvesAt source view (.lam a b)
  | letE {t v b : ConLeche.Expr} (type : ResolvesAt source view t)
      (value : ResolvesAt source view v) (body : ResolvesAt source view b) :
      ResolvesAt source view (.letE t v b)
  | proj (c : ConLeche.Name) (i : Nat) (e : ConLeche.Expr) (ci : ConLeche.ConstantInfo)
      (stored : view.find? c = some ci) (body : ResolvesAt source view e) :
      ResolvesAt source view (.proj c i e)
  | nat (value slot provider : Nat) (type : Expr) (address : source.natAddress slot = true)
      (stored : source.constType slot 0 type provider) (support : NatSlots source) :
      ResolvesAt source view (.lit (.natVal value))
  | string (value : String) (slot provider : Nat) (type : Expr)
      (address : source.stringAddress slot = some .stringType)
      (stored : source.constType slot 0 type provider) (support : StringSlots source) :
      ResolvesAt source view (.lit (.strVal value))

structure ProjectionAt (source : Environment) (view : ConLeche.Env) (t : ConLeche.ProjTable) : Prop where
  bodies : t.bodies.size = t.numFields
  scopes : ∀ b ∈ t.bodies.toList, b.hasFvar = false ∧ b.allLevelParamsDefined t.levelParams = true ∧
    b.looseBVarsBounded (t.numParams + 1) = true ∧ ResolvesAt source view b
  former : (view.find? t.structName).isSome = true

/-- Consumed annotation heads, using only the preceding history's role column. -/
inductive AnnotationEqAt (annotations : Nat → Option Nat) : ConLeche.Expr → ConLeche.Expr → Prop where
  | levels (s c : ConLeche.Expr) (same : s.lvlEq c = true) : AnnotationEqAt annotations s c
  | unary (s a : ConLeche.Expr) (slot : Nat) (u : ConLeche.Level)
      (role : annotations slot = some 1) (inner : AnnotationEqAt annotations s a) :
      AnnotationEqAt annotations s (.app (.const (indexNames.constant slot) [u]) a)
  | binary (s a x : ConLeche.Expr) (slot : Nat) (u : ConLeche.Level)
      (role : annotations slot = some 2) (inner : AnnotationEqAt annotations s a) :
      AnnotationEqAt annotations s (.app (.app (.const (indexNames.constant slot) [u]) a) x)

def AnnotationListAt (annotations : Nat → Option Nat) (ss cs : List ConLeche.Expr) : Prop :=
  ss.length = cs.length ∧ ∀ (i : Nat) s c, ss[i]? = some s → cs[i]? = some c → AnnotationEqAt annotations s c

/-- The parameter telescopes compared by the plain-rule annotation branch. -/
def ParamsAnnotationAt (annotations : Nat → Option Nat) (cvj : ConLeche.ConstantVal) (cnP : Nat)
    (cv : ConLeche.ConstantVal) (rl : ConLeche.RecRule) : Prop :=
  ∃ rd pd r p,
    cv.type.stripPis cnP = some (rd, r) ∧
    (cvj.type.instantiateLevelParams cvj.levelParams (rl.ctorLevels cvj.levelParams)).stripPis cnP =
      some (pd, p) ∧ AnnotationListAt annotations rd pd

def IotaRelationAt (annotations : Nat → Option Nat) (cvj : ConLeche.ConstantVal) (cnP : Nat)
    (cv : ConLeche.ConstantVal) (rl : ConLeche.RecRule) (minor ctor : ConLeche.IotaParts) : Prop :=
  minor.idx = ctor.idx ∧ minor.us = ctor.us ∧ minor.params = ctor.params ∧
    (ConLeche.listRel ConLeche.Expr.lvlEq minor.fieldDoms ctor.fieldDoms = true ∨
      (rl.fire = .plain ∧ ParamsAnnotationAt annotations cvj cnP cv rl ∧
        AnnotationListAt annotations minor.fieldDoms ctor.fieldDoms))

structure RulePartsAt (annotations : Nat → Option Nat)
    (find : ConLeche.Name → Option ConLeche.ConstantInfo) (cv : ConLeche.ConstantVal)
    (major pre i : Nat) (rl : ConLeche.RecRule) : Prop where
  parts : ∃ cvj np nf parent minor ctor,
    ConLeche.iotaPartsOf cv major pre i rl = some minor ∧
    find rl.ctor = some (.ctorInfo cvj np nf parent) ∧
    ConLeche.iotaPartsAt cvj np major pre rl = some ctor ∧
    IotaRelationAt annotations cvj np cv rl minor ctor

end VLean.Core.Families.Nested.PublicCheck
