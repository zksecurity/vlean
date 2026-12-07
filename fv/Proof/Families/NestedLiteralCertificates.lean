import Proof.Families.NestedLiteralInference
import Proof.CoreSoundness.Substitution
import Proof.CoreSoundness.UniverseSubstitution

/- A term-level version of the literal-inference candidate. It uses only
   the existing positive constant-type, substitution and abstraction
   judgments and syntax comparisons. This file is proof-side groundwork;
   the candidate is not an admission premise. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralCertificates
open VLean.Core VLean.CoreSoundness

inductive Typing (source : Environment) : Nat → Expr → Expr → Prop where
  | sort (d : Nat) (u : Level) : Typing source d (.sort u) (.sort (.succ u))
  | fvar (d i : Nat) (ty : Expr) (scope : i < d) : Typing source d (.fvar i ty) ty
  | const (d c arity provider : Nat) (us : List Level) (template out : Expr)
      (stored : source.constType c arity template provider)
      (levels : us.length = arity) (subst : LInst template us out) :
      Typing source d (.const c us) out
  | app (d : Nat) (f a dom body result : Expr)
      (fn : Typing source d f (.pi dom body)) (arg : Typing source d a dom)
      (subst : Inst body [a] 0 result) : Typing source d (.app f a) result
  | pi (d : Nat) (dom body opened : Expr) (u v : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened (.sort v)) :
      Typing source d (.pi dom body) (.sort (.imax u v))
  | lam (d : Nat) (dom body opened ty closed : Expr) (u : Level)
      (domain : Typing source d dom (.sort u))
      (subst : Inst body [.fvar d dom] 0 opened)
      (range : Typing source (d+1) opened ty)
      (abstract : Abs ty [.fvar d dom] d 0 closed) (scope : closed.fvb ≤ d) :
      Typing source d (.lam dom body) (.pi dom closed)

/-- Positive term-level syntax certificates translate to literal inference
derivations at any environment with the existing constant lookup agreement. -/
theorem Typing.translateOfLookup {source : Environment} {n : Names} {env : ConLeche.Env}
    (lookup : ∀ c arity provider template, source.constType c arity template provider →
      ∃ ci, env.find? (n.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = arity ∧
        ci.toConstantVal.levelParams.Nodup ∧
        ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id template)
    {d : Nat} {e ty : Expr}
    (h : Typing source d e ty) :
    NestedLiteralInference.LiteralInfer env d (term n id e) (term n id ty) := by
  induction h with
  | sort d u => exact .sort d (level n u)
  | fvar d i ty scope => exact .fvar d i (term n id ty) scope
  | const d c arity provider us template out stored levels subst =>
    obtain ⟨ci,hit,len,nd,ctype⟩ := lookup c arity provider template stored
    have lps : us.length = ci.toConstantVal.levelParams.length := levels.trans len.symm
    have sub := plainView n id ci.toConstantVal.levelParams us nd lps subst
    rw [← ctype] at sub
    rw [sub]
    exact .const d (n.constant c) (us.map (level n)) ci hit (by simpa using lps)
  | app d f a dom body result fn arg subst ihf iha =>
    rw [instOne subst n id]
    exact .app d (term n id f) (term n id a) (term n id dom) (term n id body) ihf iha
  | pi d dom body opened u v domain subst range ihd ihr =>
    rw [instOne subst n id] at ihr
    exact .pi d (term n id dom) (term n id body) (level n u) (level n v) ihd ihr
  | lam d dom body opened ty closed u domain subst range abstract scope ihd ihr =>
    rw [instOne subst n id] at ihr
    have abs := singletonAbstraction n d 0 ty dom closed abstract scope
    change NestedLiteralInference.LiteralInfer env d (.lam (term n id dom) (term n id body))
      (.forallE (term n id dom) (term n id closed))
    rw [abs]
    exact .lam d (term n id dom) (term n id body) (term n id ty) (level n u) ihd ihr

theorem Typing.translate {source : Environment} {n : Names} {env : ConLeche.Env}
    (agreement : EnvironmentAgreement source n env) {d : Nat} {e ty : Expr}
    (h : Typing source d e ty) :
    NestedLiteralInference.LiteralInfer env d (term n id e) (term n id ty) :=
  h.translateOfLookup agreement.typeLookup

theorem Typing.run {source : Environment} {n : Names} {env : ConLeche.Env}
    (agreement : EnvironmentAgreement source n env) {d : Nat} {e ty : Expr}
    (h : Typing source d e ty) :
    ConLeche.inferTypeCore .verified false env d (term n id e) = .ok (term n id ty) :=
  (h.translate agreement).run .verified false

end VLean.FamilySoundness.NestedLiteralCertificates
