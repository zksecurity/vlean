/-
Each strengthened reduction, equality, check and inference satisfies the corresponding
con-leche set-model claim (RedSem, DefEqSem, InferSemFull and InferSemIO). These
definitions, EnvModel, SetTheory, the expression and universe syntax, evaluation and
substitution in the pinned con-leche package form part of the trusted statement.
The shared translation directly imports Rules/Rel.lean. The claims use only the model
judgments. Each compatible source index map preserves
strict order on the available indices and maps them below the target depth. Under a
binder the fresh source index can therefore stand for the current model depth.
The same maps preserve derivations in the source calculus. The reduction relation
is reused verbatim, so its restriction conjunct is the identity.

An admitted type must match the declaration found by name, including its universe arity.
That declaration's universe names are distinct. An eligible value from the same
provider must match the stored definition's body. The source addresses and ambient
universe indices have explicit name maps. The witness builds a one-definition model
relative to every supplied SetTheory, with a lambda check, delta reduction and inference.
A closed proof of every proposition would in particular supply a member of the empty set.

The Rust link is by inspection only. Spec.Rules identifies the inspected functions in
crates/vlean-circuit/src/{rule.rs,rule/guard.rs,rule/order.rs,rule/simplify.rs,store.rs,
literal.rs,air.rs}, crates/vlean-hash/src/reserved.rs and crates/vlean-cert/src/lib.rs.
The circuit uses identifiers that may repeat where these rules use terms. The circuit does not check the premises marked added today. Admission of
constType and constValue, imported batch facts and the rule families omitted in
Spec.Rules.Typing and Spec.Rules.Reduction are outside this challenge. CI runs fv/verify.sh.
-/
import Spec.CoreSoundness.UniverseSubstitution
import Spec.CoreSoundness.Reindexing

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core VLean.Inclusion

theorem levelNormalization (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : LNorm u v) : (level names u).eval φ = (level names v).eval φ := by
  sorry

theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  sorry

theorem levelArrayEquality (names : Names) (φ : ConLeche.Name → Nat) (us vs : List Level)
    (h : LevelEqArray us vs) :
    (us.map (level names)).map (ConLeche.Level.eval φ) =
      (vs.map (level names)).map (ConLeche.Level.eval φ) := by
  sorry

theorem instantiateUniverses (names : Names) (φ : ConLeche.Name → Nat)
    (ps : List ConLeche.Name) (us : List Level) (nodup : ps.Nodup) (arity : us.length = ps.length)
    (e out : Expr) (h : LInstS e us out) :
    atAssignment φ (term names id out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) := by
  sorry

theorem instantiate (names : Names) (index : Nat → Nat) (e out : Expr) (xs : List Expr)
    (k : Nat) (h : Inst e xs k out) : term names index out =
      (term names index e).instantiateList (xs.map (term names index)) k := by
  sorry

theorem abstractBinder (names : Names) (d k : Nat) (e a out : Expr)
    (h : Abs e [.fvar d a] d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstract1 d k := by
  sorry

theorem abstractBinders (names : Names) (d k : Nat) (e out : Expr) (xs : List Expr)
    (h : Abs e xs d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstractRange d xs.length k := by
  sorry

theorem applicationSpine (names : Names) (index : Nat → Nat) (e head : Expr) (xs : List Expr)
    (h : Spine e head xs) : (term names index e).getAppFn = term names index head ∧
      (term names index e).getAppArgs = xs.map (term names index) := by
  sorry

theorem restriction (env : Environment) :
    (∀ a b, Red env a b → Core.Red env a b) ∧
    (∀ a b mode, DefEq env a b mode → Core.DefEq env a b mode) ∧
    (∀ a t, Check env a t → Core.Check env a t) ∧
    (∀ a t, Infer env a t → Core.Infer env a t) := by
  sorry

theorem scopePreservation (env : Environment) (available : Nat → Prop) :
    (∀ e t, Red env e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Check env e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Infer env e t → Scoped available e → Scoped available t) := by
  sorry

theorem reindexDerivations (env : Environment) (r : Reindexing) :
    (∀ a b, Red env a b → Red env (reindex r.index a) (reindex r.index b)) ∧
    (∀ a b mode, DefEq env a b mode → Scoped r.available a → Scoped r.available b →
      DefEq env (reindex r.index a) (reindex r.index b) mode) ∧
    (∀ a t, Check env a t → Scoped r.available a → Check env (reindex r.index a) (reindex r.index t)) ∧
    (∀ a t, Infer env a t → Scoped r.available a → Infer env (reindex r.index a) (reindex r.index t)) := by
  sorry

theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing) :
    Claims V source names env m φ r := by
  sorry

theorem soundnessAtDepth (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (depth : Nat) :
    Claims V source names env m φ
      ⟨fun i => i < depth, id, depth, fun _ h => h, fun _ _ _ _ h => h⟩ := by
  sorry

-- Relative to each supplied set theory, one model witnesses all three derivations.
theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      Red source (.const 0 []) (.sort .zero) ∧
      Check source (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Infer source (.const 0 []) (.sort (.succ .zero)) := by
  sorry

theorem noUniversalProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (e : Expr)
    (noFree : e.fvb = 0) : ¬Check source e (.pi (.sort .zero) (.bvar 0)) := by
  sorry

end VLean.CoreSoundness
