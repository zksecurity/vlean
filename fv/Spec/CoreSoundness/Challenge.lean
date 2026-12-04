/-
For each set theory V and modeled environment, soundness relates the transcribed Red
and strengthened Check, Infer and DefEq judgments to con-leche's set model. The pinned
library supplies no SetTheory instance. Both soundness and noUniversalProof are
relative to a supplied instance. The pinned syntax, substitution, evaluation and model definitions are trusted.
The translation imports only kernel syntax. Model/Rules/Motive.lean imports Rules/Rel.lean, so that file remains in the source import closure. The four conclusions
use the semantic claims RedSem, DefEqSem, InferSemFull
and InferSemIO over Expr.eval, including its piV and lamV interpretations of binders.

Each claim assumes Frame for the subject (both subjects for equality). storeFrame
establishes this antecedent for a store-scoped, bound-variable-closed subject under
every permitted reindexing. FvarsOk asks that each variable's value belong to the value
of its well-denoted type annotation. At a valuation satisfying this condition:
* Red preserves frame and introduces no free-variable leaf (LeavesSub). If its subject
  is WellDenoted and its value differs from pt, the reduct is WellDenoted with equal value.
* DefEq gives equal values when both terms are WellDenoted and neither value is pt.
  Proofs denote this point, so the equality conclusion is silent on proof values.
  It still compares propositions themselves as types.
* Check establishes WellDenoted for the subject, WellDenotedTy for the type, and
  membership of the subject's value in the type's value. The type satisfies Frame
  and adds no free-variable leaf.
* Infer has the same frame and leaf conclusions. Given WellDenoted for the subject,
  it gives the io-grade IORelN at its type. IORel includes the proof point, membership,
  and a hereditary function clause (IOHered). Infer alone does not establish membership.

The lookup hypothesis uses Env.find?. All type providers for a slot must agree on
the arity and translated type of its declaration, whose universe names are distinct.
A type provider at the pinned Nat address identifies the name Nat and requires Nat,
Nat.zero and Nat.succ to be stored. A typed zero or successor constructor pin fixes
its model name. The class of a typed binary primitive identifies its authenticated
operation name, and a typed Bool constructor pin identifies true or false. Since
ConstType supplies a stored declaration, con-leche proves the needed RulesInputs
operation and head laws at this slot from EnvModel alone. Successor packing uses the same stored Nat basis. String's type provider must identify String and the
stored literal package. The list, character and String.ofList heads must map to the
corresponding package names when their slot types are supplied. Literal typing uses the pinned kinds of the model.
Irrespective of slot kind, a value paired with a type from the same provider at class
zero and with the eliminator off must belong to a definition. All such translated
bodies must agree. EnvModel includes EnvWF, the constant typing and definition laws const_ty and defn,
EnvLaws and LfpOk for the recorded blocks. Their dependency closure
includes opaque or extern hash internals (mixHash, natBigHash, String.hash and the
platform word size), which the comparator checks for identity across both sides.

levelNormalization preserves a level's value at every assignment.
levelComparison gives the corresponding inequality of evaluated levels.
levelArrayEquality gives pointwise equality of the evaluated arrays.
instantiateUniverses compares simplifying substitution with declaration-local named
substitution only after evaluating every level at the given assignment.
instantiate identifies term substitution with instantiateList.
abstractBinder identifies singleton abstraction with abstract1 at the supplied cutoff.
abstractBinders identifies bulk abstraction with abstractRange in store list order.
applicationSpine recovers both the head and the ordered arguments.
instantiateUniversesPlain gives exact syntactic agreement for ordinary universe substitution.
projectionCursor follows the constructor telescope through the supplied arguments.
projectionResult identifies the domain of the residual pi. These two structural facts
use open inference and reduction buses. Projection typing and reduction are outside Claims.
exactEtaFields identifies the ordered list of projections in an exact eta expansion.
etaFieldValues compares the value of each supplied field to its projection, under the
model conditions in DefEqListSem. etaMajorConstructor recovers the fabricated head
and arguments, the inductive shape and the constructor arity. Structure and unit-like equality are outside Claims.
recursorApplication proves that the iota RHS is universe-instantiated and applied
to the recursor prefix, constructor fields and tail, in that order. It does not assert
that firing the recursor preserves denotation. RecData and SlotPrivate in the closed
fragment only test whether a recursor is partially applied. The stuck and partial quotient
guards recognize eliminators by slot kind. quotientIndSound covers one
Quot.ind reduction with closed-core premises; the standalone row does not enlarge Red.
Its head denotes the proof point, so the content here is frame and leaf preservation
for the reduct. The named, typed Quot.ind pin must map to the basis name Quot.ind.
quotientIndWitness installs Eq and the required quotient declarations in one model and fires an untyped reduction row.
Quot.lift reduction remains outside the semantic results.

modelWitness supplies one definition and a model with a delta step, a check of the
identity lambda, inference for the constant, equality of lambdas with different open
bodies, and a checked store-scoped free variable at depth one. noModelUniversalConstant
excludes a modeled declaration of type ∀ P : Prop, P, whose interpretation would
require a member of the empty set. noUniversalProof rules out checking a closed term
at that type. naturalLiteralWitness installs the Nat basis and witnesses both typing
grades and the literal operation inputs at every universe assignment. stringLiteralWitness
adds seven type-shaped declarations to the Nat basis and checks and expands a Unicode
literal in one model. It witnesses the lookup assumptions without certifying admission.

Index maps preserve strict order on available indices and map them below model depth.
A fresh source binder can map to that depth. Red is reused, so its restriction is the identity.
The circuit uses identifiers that may repeat where these rules use terms. The marked
additional typing premises are proposed circuit checks. Admission, batch imports and
families omitted in Spec.Rules are outside this claim. The Rust link is by inspection
of crates/vlean-circuit/src/{rule.rs,rule/guard.rs,rule/natural.rs,rule/string.rs,rule/order.rs,rule/simplify.rs,
rule/projection.rs,rule/structure.rs,rule/quotient.rs,
store.rs,literal.rs,air.rs}, crates/vlean-hash/src/{reserved.rs,lib.rs,quotient.rs} and crates/vlean-cert/src/lib.rs.
fv/verify.sh checks the Lean statements using the comparator and the pinned dependency.
-/
import Spec.Core.QuotientExamples
import Spec.Rules.RecursorRows
import Spec.Rules.StructureRows
import Spec.Rules.ProjectionRows
import ConLeche.Model.Rules.Inputs
import Spec.CoreSoundness.UniverseSubstitution
import Spec.CoreSoundness.Reindexing

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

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

theorem instantiateUniversesPlain (names : Names) (index : Nat → Nat) (params : List ConLeche.Name)
    (us : List Level) (distinct : params.Nodup) (arity : us.length = params.length)
    (e out : Expr) (h : LInst e us out) :
    term names index out =
      (term (declarationNames names params) id e).instantiateLevelParams params (us.map (level names)) := by
  sorry

theorem projectionCursor (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x t : Expr) (prop : Bool) (args : List Expr) (out : Expr)
    (h : ProjectionRows.Cursor infer red c x np prop t args out) :
    ConLeche.piResidual (term names index t) (args.map (term names index)) = some (term names index out) := by
  sorry

theorem projectionResult (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x family t out : Expr) (args : List Expr)
    (h : ProjectionRows.Result infer red c x family t args np out) :
    ∃ b, ConLeche.piResidual (term names index t) (args.map (term names index)) =
      some (.forallE (term names index out) b) := by
  sorry

theorem exactEtaFields (names : Names) (index : Nat → Nat) (eq : Expr → Expr → Bool → Prop)
    (c : Nat) (a : Expr) (fields : List Expr) (h : StructureRows.EtaFields eq c a true fields) :
    fields.map (term names index) = ConLeche.etaProjs (names.constant c) (term names index a) fields.length := by
  sorry

theorem etaFieldValues (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing)
    (c : Nat) (a : Expr) (exactFields : Bool) (fields : List Expr)
    (h : StructureRows.EtaFields (DefEq source) c a exactFields fields)
    (subject : Scoped r.available a) (fieldScope : ∀ f ∈ fields, Scoped r.available f) :
    ConLeche.Model.Rules.DefEqListSem m.M φ r.depth (fields.map (term names r.index))
      (ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length) := by
  sorry

theorem etaMajorConstructor (names : Names) (index : Nat → Nat) (ds : ProjectionRows.Declarations)
    (eq : Expr → Expr → Bool → Prop) (infer red : Expr → Expr → Prop) (a b : Expr)
    (h : StructureRows.EtaMajor ds eq infer red a b) :
    ∃ (c k : Nat) (us : List Level) (params : List Expr) (nf : Nat), ds.ctorOf k c 0 ∧
      ds.indData c params.length 0 1 0 ∧ (∃ q, ds.ctorData k params.length nf q) ∧
      term names index b = ConLeche.Expr.mkAppN (.const (names.constant k) (us.map (level names)))
        (params.map (term names index) ++ ConLeche.etaProjs (names.constant c) (term names index a) nf) := by
  sorry

theorem recursorApplication (names : Names) (index : Nat → Nat) (φ : ConLeche.Name → Nat)
    (ds : RecursorRows.Declarations) (w : RecursorRows.Row) (out : Expr)
    (params : List ConLeche.Name) (distinct : params.Nodup) (arity : w.levels.length = params.length)
    (h : RecursorRows.Fire ds w out) :
    atAssignment φ (term names index out) =
      atAssignment φ (ConLeche.Expr.mkAppN
        ((term (declarationNames names params) id w.rhs).instantiateLevelParams params
          (w.levels.map (level names)))
        ((w.prefix ++ w.fields ++ w.tail).map (term names index))) := by
  sorry

theorem quotientIndSound (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (pin : QuotientIndAgreement source names)
    (index : Nat → Nat) (depth : Nat) (e out : Expr)
    (h : QuotientRows.Reduction source (Red source) (DefEq source) .ind e out) :
    ConLeche.Model.Rules.RedSem m.M φ depth (term names index e) (term names index out) := by
  sorry

theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.quotEnv names env ∧ QuotientIndAgreement Examples.quotEnv names ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Reduction Examples.quotEnv (Red Examples.quotEnv) (DefEq Examples.quotEnv) .ind
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) := by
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

theorem storeFrame (names : Names) (r : Reindexing) (e : Expr)
    (valid : StoreScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) := by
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

theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      Red source (.const 0 []) (.sort .zero) ∧
      Check source (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Infer source (.const 0 []) (.sort (.succ .zero)) ∧
      DefEq source (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Check source (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      StoreScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) := by
  sorry

theorem naturalLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement source names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.natLit 16777216) (.const 0 []) ∧ Infer source (.natLit 0) (.const 0 []) ∧
      Red source (.natLit 0) (.const 1 []) ∧ Red source (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by
  sorry

theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement source names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.strLit "λ") (.const 0 []) ∧
      ∃ arg, DefEq source (.strLit "λ") (.app (.const 1 []) arg) true := by
  sorry

theorem noModelUniversalConstant (V : Type _) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (name : ConLeche.Name) (ci : ConLeche.ConstantInfo) (found : env.find? name = some ci)
    (type : ci.toConstantVal.type = .forallE (.sort .zero) (.bvar 0)) :
    ¬Nonempty (ConLeche.Model.EnvModel V env) := by
  sorry

theorem noUniversalProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (e : Expr)
    (noFree : e.fvb = 0) : ¬Check source e (.pi (.sort .zero) (.bvar 0)) := by
  sorry

end VLean.CoreSoundness
