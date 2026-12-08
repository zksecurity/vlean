/-
Finite normalization for the planned public nested rule. Rust still checks
a private mutual block. This module does not change admission.

Heads are read at an explicit public stage. A view's type-only entry never
supplies rigidity. Definition steps read the finite authenticated view and
instantiate its stored body; no normalization result of a checker is a
premise. Container discovery in declared constructors is separately kept
literal by `RootSites`.
-/
import Spec.Rules.Families.NestedPublicWalk

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-- Head beta and let reduction, including a function under applications. -/
inductive HeadReduction : ConLeche.Expr → ConLeche.Expr → Prop where
  | refl (e : ConLeche.Expr) : HeadReduction e e
  | beta (ty body a : ConLeche.Expr) :
      HeadReduction (.app (.lam ty body) a) (body.instantiate1 a)
  | zeta (ty v body : ConLeche.Expr) :
      HeadReduction (.letE ty v body) (body.instantiate1 v)
  | app {f g : ConLeche.Expr} (step : HeadReduction f g) (a : ConLeche.Expr) :
      HeadReduction (.app f a) (.app g a)
  | trans {a b c : ConLeche.Expr} (first : HeadReduction a b) (rest : HeadReduction b c) :
      HeadReduction a c

/-- The rigid cases of `Inert`, read from the stage's fixed columns. -/
inductive RigidTerm (stage : Context) : Expr → Prop where
  | pi (a b : Expr) : RigidTerm stage (.pi a b)
  | fvar (e : Expr) (i : Nat) (ty : Expr) (args : List Expr)
      (spine : Spine e (.fvar i ty) args) : RigidTerm stage e
  | family (e : Expr) (i arity provider : Nat) (us : List Level) (args : List Expr) (template : Expr)
      (spine : Spine e (.const i us) args)
      (typed : stage.1.constType i arity template provider)
      (inductiveSlot : stage.2.isInd i = true) : RigidTerm stage e

def EncodedRigid (stage : Context) (ps : List ConLeche.Name) (e : ConLeche.Expr) : Prop :=
  e.looseBVarsBounded 0 = true ∧ ∃ raw, encode ps raw = e ∧ RigidTerm stage raw

/-- Normalization used by inference: head reduction to an inert stage term. -/
def HeadNormalAt (stage : Context) (ps : List ConLeche.Name)
    (e nf : ConLeche.Expr) : Prop :=
  HeadReduction e nf ∧ RawInert stage ps nf

/-- A chain of stored definition unfoldings; the index counts delta steps.
The final type is rigid. Each head reduction between lookups is explicit. -/
inductive DefinitionPath (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env) :
    Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | stop {e nf : ConLeche.Expr} (steps : HeadReduction e nf)
      (rigid : EncodedRigid stage ps nf) : DefinitionPath stage ps view 0 e nf
  | delta {n : Nat} {e h nf : ConLeche.Expr} (steps : HeadReduction e h)
      (c : ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
      (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint)
      (head : h = ConLeche.Expr.mkAppN (.const c us) args)
      (stored : view.find? c = some (.defnInfo cv value hint))
      (arity : us.length = cv.levelParams.length)
      (rest : DefinitionPath stage ps view n
        (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) nf) :
      DefinitionPath stage ps view (n + 1) e nf

/-- The circuit's explicit limit on stored-definition unfoldings. -/
def normalizationLimit : Nat := 4096

/-- A bounded normalization relation. The walk uses its definition-chain
branch only for ordinary leaves; recursive leaves use `HeadNormalAt`.
`RootSites` additionally checks declared occurrence sites before reduction. -/
def NormalAt (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (e nf : ConLeche.Expr) : Prop :=
  HeadNormalAt stage ps e nf ∨
    ∃ n, n ≤ normalizationLimit ∧ DefinitionPath stage ps view n e nf

/-- A telescope ending in a sort, independently of its universe expression. -/
def endsInSort : ConLeche.Expr → Bool
  | .sort _ => true
  | .forallE _ body => endsInSort body
  | _ => false

/-- A positive non-proof head reading, using only types from the fixed view. -/
def nonProofHead (view : ConLeche.Env) : ConLeche.Expr → Bool
  | .sort _ | .forallE _ _ | .lit _ => true
  | .fvar _ type => endsInSort type
  | .const c us => match view.find? c with
      | some ci => us.length == ci.toConstantVal.levelParams.length && endsInSort ci.toConstantVal.type
      | none => false
  | .app f _ => nonProofHead view f
  | .lam _ body | .letE _ _ body => nonProofHead view body
  | .bvar _ | .proj _ _ _ => false

end VLean.Core.Families.Nested.PublicCheck
