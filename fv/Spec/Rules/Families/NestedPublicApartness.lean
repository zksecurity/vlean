/-
Rigid apartness for the planned public nested rule. Rust has not implemented
the replacement. A derivation uses public stage heads, positive inference,
syntactic separation and explicit universe readings. No conversion failure
or checker verdict is a premise. It is intentionally limited to the rigid
sort-typed terms needed by the nested class keys.
-/
import Spec.Rules.Families.NestedPublicInference

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-- Free-variable and staged family spines; Pis are not rigid atoms here. -/
inductive ApartInert (stage : Context) : ConLeche.Expr → Prop where
  | fvar (i : Nat) (type : ConLeche.Expr) : ApartInert stage (.fvar i type)
  | family (i arity provider : Nat) (template : Expr) (us : List ConLeche.Level)
      (typed : stage.1.constType i arity template provider)
      (inductiveSlot : stage.2.isInd i = true) :
      ApartInert stage (.const (indexNames.constant i) us)
  | app {f : ConLeche.Expr} (a : ConLeche.Expr) (head : ApartInert stage f) :
      ApartInert stage (.app f a)

/-- Syntactic head or spine-length separation. -/
inductive DirectApart : ConLeche.Expr → ConLeche.Expr → Prop where
  | fvars {i j : Nat} {t u : ConLeche.Expr} (different : i ≠ j) :
      DirectApart (.fvar i t) (.fvar j u)
  | consts {c c' : ConLeche.Name} {us vs : List ConLeche.Level} (different : c ≠ c') :
      DirectApart (.const c us) (.const c' vs)
  | fvarConst {i : Nat} {t : ConLeche.Expr} {c : ConLeche.Name} {us : List ConLeche.Level} :
      DirectApart (.fvar i t) (.const c us)
  | constFvar {i : Nat} {t : ConLeche.Expr} {c : ConLeche.Name} {us : List ConLeche.Level} :
      DirectApart (.const c us) (.fvar i t)
  | fvarApp {i : Nat} {t f a : ConLeche.Expr} : DirectApart (.fvar i t) (.app f a)
  | appFvar {i : Nat} {t f a : ConLeche.Expr} : DirectApart (.app f a) (.fvar i t)
  | constApp {c : ConLeche.Name} {us : List ConLeche.Level} {f a : ConLeche.Expr} :
      DirectApart (.const c us) (.app f a)
  | appConst {c : ConLeche.Name} {us : List ConLeche.Level} {f a : ConLeche.Expr} :
      DirectApart (.app f a) (.const c us)
  | lengths {f a g b : ConLeche.Expr}
      (different : (ConLeche.Expr.app f a).getAppArgs.length ≠
        (ConLeche.Expr.app g b).getAppArgs.length) : DirectApart (.app f a) (.app g b)

structure ApartPairAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) (x y : ConLeche.Expr) : Prop where
  left : ApartInert stage x
  right : ApartInert stage y
  different : (x == y) = false
  leftTyped : ∃ u, InferAt source stage ps view d x (.sort u)
  rightTyped : ∃ v, InferAt source stage ps view d y (.sort v)
  nonProof : (nonProofHead view x || nonProofHead view y) = true

/-- The declared type of an atom is a telescope into a positively non-Prop sort. -/
def ApartHeadData (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) (head : ConLeche.Expr) : Prop :=
  ∃ type u, InferAt source stage ps view d head type ∧ endsInSort type = true ∧
    InferAt source stage ps view d type (.sort u) ∧ ConLeche.Level.isEquiv u .zero = some false

structure ApartHeadsAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) (x y : ConLeche.Expr) : Prop where
  left : ApartInert stage x
  right : ApartInert stage y
  different : (x == y) = false
  direct : DirectApart x y
  nonProof : (nonProofHead view x || nonProofHead view y) = true
  leftData : ApartHeadData source stage ps view d x
  rightData : ApartHeadData source stage ps view d y

mutual
inductive ApartAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) : ConLeche.Expr → ConLeche.Expr → Prop where
  | direct {x y : ConLeche.Expr} (pair : ApartPairAt source stage ps view d x y)
      (shape : DirectApart x y) : ApartAt source stage ps view d x y
  | spine {x y : ConLeche.Expr} (pair : ApartPairAt source stage ps view d x y)
      (heads : x.getAppFn = y.getAppFn) (lengths : x.getAppArgs.length = y.getAppArgs.length)
      (args : ApartArgsAt source stage ps view d x.getAppArgs y.getAppArgs) :
      ApartAt source stage ps view d x y
  | heads {f a g b : ConLeche.Expr} (pair : ApartPairAt source stage ps view d (.app f a) (.app g b))
      (lengths : (ConLeche.Expr.app f a).getAppArgs.length = (ConLeche.Expr.app g b).getAppArgs.length)
      (atoms : ApartHeadsAt source stage ps view d
        (ConLeche.Expr.app f a).getAppFn (ConLeche.Expr.app g b).getAppFn) :
      ApartAt source stage ps view d (.app f a) (.app g b)

inductive ApartArgsAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (d : Nat) : List ConLeche.Expr → List ConLeche.Expr → Prop where
  | here {a b : ConLeche.Expr} {as bs : List ConLeche.Expr}
      (apart : ApartAt source stage ps view d a b) : ApartArgsAt source stage ps view d (a :: as) (b :: bs)
  | skip {a b : ConLeche.Expr} {as bs : List ConLeche.Expr} (same : LevelShape a b)
      (rest : ApartArgsAt source stage ps view d as bs) : ApartArgsAt source stage ps view d (a :: as) (b :: bs)
end

end VLean.Core.Families.Nested.PublicCheck
