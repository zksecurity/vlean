/-
Positive comparisons for the public nested rule. These derivations compare
encoded public terms; they contain neither conversion verdicts nor internal
names.

Only the measured cases are included: equality, sort levels and Pi shapes,
two-argument identity wrappers, closed monomorphic value aliases, shared
head beta/let reducts, and Pi telescopes opened in the checker's order.
-/
import Spec.Rules.Families.NestedPublicNormalization

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck

/-- Equal syntax, except for positively equivalent levels at sorts and Pis. -/
inductive LevelShape : ConLeche.Expr → ConLeche.Expr → Prop where
  | refl (e : ConLeche.Expr) : LevelShape e e
  | sort (u v : ConLeche.Level) (levels : ConLeche.Level.isEquiv u v = some true) :
      LevelShape (.sort u) (.sort v)
  | pi {a b a' b' : ConLeche.Expr} (domain : LevelShape a a') (body : LevelShape b b') :
      LevelShape (.forallE a b) (.forallE a' b')

/-- A stored two-argument wrapper with the identity body. -/
def WrapperAt (view : ConLeche.Env) (c u : ConLeche.Name) (second : ConLeche.Expr) : Prop :=
  ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint)
      (a b : ConLeche.Expr) (v : ConLeche.Level),
    view.find? c = some (.defnInfo cv (.lam (.sort (.param u)) (.lam second (.bvar 1))) hint) ∧
    cv.levelParams = [u] ∧ cv.type = .forallE a (.forallE b (.sort v))

def wrapperApp (c : ConLeche.Name) (u : ConLeche.Level) (type value : ConLeche.Expr) :
    ConLeche.Expr := .app (.app (.const c [u]) type) value

/-- A stored monomorphic definition of a type whose value is read literally. -/
def ValueAliasAt (view : ConLeche.Env) (c : ConLeche.Name) (value : ConLeche.Expr) : Prop :=
  ∃ (cv : ConLeche.ConstantVal) (hint : ConLeche.ReducibilityHint) (u : ConLeche.Level),
    view.find? c = some (.defnInfo cv value hint) ∧ cv.levelParams = [] ∧ cv.type = .sort u

inductive ScalarCompare (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env) :
    ConLeche.Expr → ConLeche.Expr → Prop where
  | levels {a b : ConLeche.Expr} (shape : LevelShape a b) : ScalarCompare stage ps view a b
  | wrapper (c u : ConLeche.Name) (second : ConLeche.Expr) (level : ConLeche.Level)
      (type value : ConLeche.Expr) (stored : WrapperAt view c u second)
      (rigid : EncodedRigid stage ps type) :
      ScalarCompare stage ps view type (wrapperApp c level type value)
  | wrapperRev (c u : ConLeche.Name) (second : ConLeche.Expr) (level : ConLeche.Level)
      (type value : ConLeche.Expr) (stored : WrapperAt view c u second)
      (rigid : EncodedRigid stage ps type) :
      ScalarCompare stage ps view (wrapperApp c level type value) type
  /-- A wrapper around a monomorphic type definition. Lazy delta may unfold
  either definition first, so authenticate both and the rigid alias body. -/
  | wrapperAlias (c u : ConLeche.Name) (second : ConLeche.Expr) (level : ConLeche.Level)
      (C : ConLeche.Name) (T value : ConLeche.Expr) (stored : WrapperAt view c u second)
      (alias : ValueAliasAt view C T) (rigid : EncodedRigid stage ps T) :
      ScalarCompare stage ps view (.const C []) (wrapperApp c level (.const C []) value)
  | wrapperAliasRev (c u : ConLeche.Name) (second : ConLeche.Expr) (level : ConLeche.Level)
      (C : ConLeche.Name) (T value : ConLeche.Expr) (stored : WrapperAt view c u second)
      (alias : ValueAliasAt view C T) (rigid : EncodedRigid stage ps T) :
      ScalarCompare stage ps view (wrapperApp c level (.const C []) value) (.const C [])
  | alias (c : ConLeche.Name) (type : ConLeche.Expr) (stored : ValueAliasAt view c type)
      (rigid : EncodedRigid stage ps type) : ScalarCompare stage ps view (.const c []) type
  | aliasRev (c : ConLeche.Name) (type : ConLeche.Expr) (stored : ValueAliasAt view c type)
      (rigid : EncodedRigid stage ps type) : ScalarCompare stage ps view type (.const c [])
  | head {a b type : ConLeche.Expr} (rigid : EncodedRigid stage ps type)
      (left : HeadReduction a type) (right : HeadReduction b type)
      (nonProof : (nonProofHead view a || nonProofHead view b) = true) :
      ScalarCompare stage ps view a b

/-- The circuit's explicit bound on a comparison telescope. -/
def comparisonLimit : Nat := 4096

mutual
/-- Pi comparison and its opened domain comparisons share a finite derivation. -/
inductive CompareDerivation (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env) :
    Nat → Nat → ConLeche.Expr → ConLeche.Expr → Prop where
  | scalar (fuel depth : Nat) {a b : ConLeche.Expr} (leaf : ScalarCompare stage ps view a b) :
      CompareDerivation stage ps view fuel depth a b
  | pi {fuel depth : Nat} {a b a' b' : ConLeche.Expr}
      (telescope : TelescopeComparison stage ps view fuel depth [] a b a' b') :
      CompareDerivation stage ps view (fuel + 1) depth (.forallE a b) (.forallE a' b')

/-- Bulk opening uses the second telescope's fresh variable on both sides. -/
inductive TelescopeComparison (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env) :
    Nat → Nat → List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr →
      ConLeche.Expr → ConLeche.Expr → Prop where
  | next {fuel depth : Nat} {fvs : List ConLeche.Expr} {a a' t b t' b' : ConLeche.Expr}
      (domain : CompareDerivation stage ps view (fuel + 1) depth
        (a.instantiateList fvs) (a'.instantiateList fvs))
      (rest : TelescopeComparison stage ps view fuel (depth + 1)
        (.fvar depth (a'.instantiateList fvs) :: fvs) t b t' b') :
      TelescopeComparison stage ps view (fuel + 1) depth fvs a (.forallE t b) a' (.forallE t' b')
  | last {fuel depth : Nat} {fvs : List ConLeche.Expr} {a b a' b' : ConLeche.Expr}
      (domain : CompareDerivation stage ps view fuel depth
        (a.instantiateList fvs) (a'.instantiateList fvs))
      (terminal : (match b, b' with
        | .forallE _ _, .forallE _ _ => false | _, _ => true) = true)
      (body : CompareDerivation stage ps view fuel (depth + 1)
        (b.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))
        (b'.instantiateList (.fvar depth (a'.instantiateList fvs) :: fvs))) :
      TelescopeComparison stage ps view fuel depth fvs a b a' b'
end

def CompareAt (stage : Context) (ps : List ConLeche.Name) (view : ConLeche.Env)
    (depth : Nat) (a b : ConLeche.Expr) : Prop :=
  ∃ fuel, fuel ≤ comparisonLimit ∧ CompareDerivation stage ps view fuel depth a b

end VLean.Core.Families.Nested.PublicCheck
