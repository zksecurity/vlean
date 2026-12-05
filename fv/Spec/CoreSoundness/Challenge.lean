/-
soundness interprets every scoped derivation of the strengthened core in a
con-leche set model. Check gives membership in the type. For a well-denoted
subject Infer gives IORelN, including proof points and hereditary function
behavior. Reduction and conversion preserve denotation under their
well-denotedness and nonproof hypotheses. The scoped claims use a frame and typed free-variable assignments.

The hypotheses are EnvModel, nine agreements identifying source lookups with
the model's declarations and rules, and an order-preserving free-variable map
below the target depth. The agreements cover constants and reserved names,
quotients (lift and ind), projections (tables and field bodies), structure eta,
and recursors (rules, major domain and K). SetTheory V is supplied by the caller.
Locality replays derivations in slices containing a closed set that supports
their subjects. pinLocality uses per-read eligibility for implicit pins.

Rust mirror by inspection at accc4236a265b9d4078b848cd3bd99dc85f6b112.
Spec/Rules cites the corresponding functions in crates/vlean-circuit/src,
the reserved values in crates/vlean-hash/src and the certificate syntax in
crates/vlean-cert/src/lib.rs. Lean works on decoded terms and catalog rule names
without bus numbering, batch imports, digest comparisons or all circuit range
bounds. verify.py checks the Lean statements with comparator. The core mirror
has no differential CI check. Con-leche is pinned at
f619b39396be03e2a51ee96aa9ff20f9df6f3b78 (Kernel.Expr, Kernel.Basis.Names,
Model.Rules.Motive and Model.Rules.Inputs and their imports).

Added premises for the strengthened core (optional conversion can use either mode)
Rule                           Additional check
red-nat-succ-lit               Read the typed zero constructor for packing.
check/infer-nat                Read typed zero and succ.
check/infer-string             Also read typed ofList, listNil, listCons and charOfNat.
defeq-lam                      Check unequal opened bodies and compare their types.
defeq-eta                      Check the opened body, instantiate the function codomain and compare the types.
red-proj, red-proj-string      Match constructor ordinal zero and arities for an unindexed one-constructor family.
check/infer-proj               Read the unindexed former's type. Expose a non-Prop sort or certify the selected
                               and earlier dependent proof fields using a plain universe instantiation.
defeq-struct                   Expose the major's family spine and compare its arity, universes and parameters.
defeq-unit                     Check the lambda in the lambda/Pi corner.
red-iota{,-succ,-string,-eta}  Read constructor arities and recursor Pi prefix. Require a positive former or open
                               the recursor and constructor telescopes, check arguments and compare universes,
                               parameters and result indices at the major domain.
eta-major                      Check the fabricated constructor's universe arity.
red-iota-k                     Read constructor arities and recursor Pi prefix. Infer the major type's sort
                               (with optional reduction) and require level zero.
red-quot-lift                  Require a positive carrier universe or check the representative at the carrier.
pinLocality (separate)         For set-based eligibility, require the empty set at implicit ConstType reads.

Restrictions. Projections exclude indexed one-constructor families. Data
projections and their eta uses can fail when the former's terminal sort is only
exposed by reduction, as with a structure declared in an alias of Type.

Catalog reachability (docs/rule-fields.json)
Core soundness, semantic conclusion                 81
Core soundness, premise only                       142
Independent level theorems                          13
Point admission soundness                            4
Term admission witnesses (quotient 4, family 37)   41
Structural rules outside the challenges            22
No Lean rule                                       70
Total                                             373
Family counts include the term cases combined in FamilyStep. See
Proof/CoreSoundness/Solution.lean for the rule groups.
-/
import Spec.CoreSoundness.Locality
import Spec.CoreSoundness.RecursiveRecursor
import Spec.CoreSoundness.Quotient
import Spec.CoreSoundness.Structure
import Spec.CoreSoundness.ProjectionTyping
import Spec.CoreSoundness.QuotientLiftExample
import Spec.CoreExamples.NaturalExamples
import Spec.CoreExamples.StringExamples
import Spec.CoreExamples.QuotientExamples
import Spec.CoreSoundness.Recursor
import Spec.CoreSoundness.RecursorK
import Spec.Rules.StructureRows
import Spec.Rules.ProjectionRows
import ConLeche.Model.Rules.Inputs
import Spec.CoreSoundness.LevelEvaluation
import Spec.CoreSoundness.Reindexing

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

-- Interpret all four judgments under any compatible reindexing.
theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (facts : Recursive.Agreements source ds names env) (r : Reindexing) :
    Recursive.FullClaims V source ds names env m φ r := by sorry

-- No closed term proves every proposition, even with all recursive rows available.
theorem noUniversalRecursiveProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (pa : ProjectionAgreement ds.toDeclarations names env)
    (ba : ProjectionBodiesAgree ds.toDeclarations names env) (st : StructureAgreement ds.toDeclarations names env)
    (ra : RecursorAgreement source ds names env) (da : Recursive.RecursorDomainAgreement source ds names env)
    (ka : RecursorKAgreement source ds names env) (ql : QuotientLiftAgreement source names)
    (qi : QuotientIndAgreement source names) (e : Expr) (noFree : e.fvb = 0) :
    ¬ Recursive.Full source ds (.check e (.pi (.sort .zero) (.bvar 0))) := by
  sorry

-- The strengthened core cannot check a term without free variables at ∀ P : Prop, P in a modeled environment.
theorem noUniversalProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (e : Expr)
    (noFree : e.fvb = 0) : ¬Core.Recursive.Check (Recursive.Base source) e (.pi (.sort .zero) (.bvar 0)) := by sorry

-- Erasing the extra checks maps each fact in the strengthened tree to the same circuit fact.
theorem restriction (source : Environment) (ds : RecursorRows.Declarations) (f : Core.Recursive.Fact)
    (h : Recursive.Full source ds f) : Core.Recursive.Full source ds f := by sorry

-- The ordinary and strengthened circuit trees both replay. The available slots
-- may strictly contain keep. Only keep itself must be closed under dependencies.
theorem coreLocality (s : Environment) (ds : RecursorRows.Declarations) (keep available : Nat → Prop)
    (closed : Locality.Closed s ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Core.Recursive.Full s ds f → Locality.Output keep f ∧
      Core.Recursive.Full (Locality.source s available) (Locality.tables ds available) f) ∧
    (Recursive.Full s ds f → Locality.Output keep f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  sorry

-- Any slice containing the kept constants can replay the base derivation at its
-- original providers. Reduction and typing also certify the constants of their output.
theorem baseLocality (s : Environment) (keep available : Nat → Prop)
    (closed : Locality.ClosedBase s keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Core.Recursive.Base s f → Locality.Output keep f ∧ Core.Recursive.Base (Locality.source s available) f) ∧
    (Recursive.Base s f → Locality.Output keep f ∧ Recursive.Base (Locality.source s available) f) := by
  sorry

-- A producer can instead establish eligibility at each address-selected read.
-- A pin which never fires places no obligation on keep.
theorem pinLocality (s : Environment) (ds : RecursorRows.Declarations) (eligible : Nat → Bool)
    (keep available : Nat → Prop) (closed : Locality.Closed (Locality.pinSource s eligible) ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Locality.PinTree false s ds eligible f → Locality.Output keep f ∧
      Locality.PinTree false (Locality.source s available) (Locality.tables ds available) eligible f ∧
      Core.Recursive.Full (Locality.source s available) (Locality.tables ds available) f) ∧
    (Locality.PinTree true s ds eligible f → Locality.Output keep f ∧
      Locality.PinTree true (Locality.source s available) (Locality.tables ds available) eligible f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  sorry

-- Empty-set eligibility suffices for the pin clause of the masked source.
theorem implicitPinsKept (s : Environment) (eligible : Nat → Bool) (keep : Nat → Prop)
    (included : ∀ c, eligible c = true → keep c) (c n : Nat)
    (pin : Locality.ImplicitPin (Locality.pinSource s eligible) c n) : keep c := by
  sorry

-- Normalization preserves a level's value at every assignment.
theorem levelNormalization (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : LNorm u v) : (level names u).eval φ = (level names v).eval φ := by
  sorry

-- Comparison implies the corresponding inequality of evaluated levels.
theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  sorry

-- Array equality gives pointwise equality of evaluated levels.
theorem levelArrayEquality (names : Names) (φ : ConLeche.Name → Nat) (us vs : List Level)
    (h : LevelEqArray us vs) :
    (us.map (level names)).map (ConLeche.Level.eval φ) =
      (vs.map (level names)).map (ConLeche.Level.eval φ) := by
  sorry

-- Simplifying substitution agrees with declaration-local named substitution after level evaluation.
theorem instantiateUniverses (names : Names) (φ : ConLeche.Name → Nat)
    (ps : List ConLeche.Name) (us : List Level) (nodup : ps.Nodup) (arity : us.length = ps.length)
    (e out : Expr) (h : LInstS e us out) :
    atAssignment φ (term names id out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) := by
  sorry

-- Inst agrees with instantiateList at the indicated cutoff.
theorem instantiate (names : Names) (index : Nat → Nat) (e out : Expr) (xs : List Expr)
    (k : Nat) (h : Inst e xs k out) : term names index out =
      (term names index e).instantiateList (xs.map (term names index)) k := by
  sorry

-- Singleton abstraction agrees with abstract1.
theorem abstractBinder (names : Names) (d k : Nat) (e a out : Expr)
    (h : Abs e [.fvar d a] d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstract1 d k := by
  sorry

-- Bulk abstraction agrees with abstractRange in store list order.
theorem abstractBinders (names : Names) (d k : Nat) (e out : Expr) (xs : List Expr)
    (h : Abs e xs d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstractRange d xs.length k := by
  sorry

-- Spine recovers the head and the arguments in application order.
theorem applicationSpine (names : Names) (index : Nat → Nat) (e head : Expr) (xs : List Expr)
    (h : Spine e head xs) : (term names index e).getAppFn = term names index head ∧
      (term names index e).getAppArgs = xs.map (term names index) := by
  sorry

-- Ordinary universe substitution agrees syntactically with con-leche.
theorem instantiateUniversesPlain (names : Names) (index : Nat → Nat) (params : List ConLeche.Name)
    (us : List Level) (distinct : params.Nodup) (arity : us.length = params.length)
    (e out : Expr) (h : LInst e us out) :
    term names index out =
      (term (declarationNames names params) id e).instantiateLevelParams params (us.map (level names)) := by
  sorry

-- An open cursor peels the constructor telescope through the supplied arguments.
theorem projectionCursor (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x t : Expr) (prop : Bool) (args : List Expr) (out : Expr)
    (h : ProjectionRows.Cursor infer red c x np prop t args out) :
    ConLeche.piResidual (term names index t) (args.map (term names index)) = some (term names index out) := by
  sorry

-- The projection result is the domain of the residual Pi.
theorem projectionResult (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x family t out : Expr) (args : List Expr)
    (h : ProjectionRows.Result infer red c x family t args np out) :
    ∃ b, ConLeche.piResidual (term names index t) (args.map (term names index)) =
      some (.forallE (term names index out) b) := by
  sorry

-- Exact eta fields are the ordered projections of the major.
theorem exactEtaFields (names : Names) (index : Nat → Nat) (eq : Expr → Expr → Bool → Prop)
    (c : Nat) (a : Expr) (fields : List Expr) (h : StructureRows.EtaFields eq c a true fields) :
    fields.map (term names index) = ConLeche.etaProjs (names.constant c) (term names index a) fields.length := by
  sorry

-- Under DefEqListSem each field has the value of its projection.
theorem etaFieldValues (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing)
    (c : Nat) (a : Expr) (exactFields : Bool) (fields : List Expr)
    (h : StructureRows.EtaFields (Core.Recursive.DefEq (Recursive.Base source)) c a exactFields fields)
    (subject : Scoped r.available a) (fieldScope : ∀ f ∈ fields, Scoped r.available f) :
    ConLeche.Model.Rules.DefEqListSem m.M φ r.depth (fields.map (term names r.index))
      (ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length) := by sorry

-- Recover the fabricated head, its arguments and its declaration counts.
theorem etaMajorConstructor (names : Names) (index : Nat → Nat) (ds : ProjectionRows.Declarations)
    (eq : Expr → Expr → Bool → Prop) (infer red : Expr → Expr → Prop) (a b : Expr)
    (h : StructureRows.EtaMajor ds eq infer red a b) :
    ∃ (c k : Nat) (us : List Level) (params : List Expr) (nf : Nat), ds.ctorOf k c 0 ∧
      ds.indData c params.length 0 1 0 ∧ (∃ q, ds.ctorData k params.length nf q) ∧
      term names index b = ConLeche.Expr.mkAppN (.const (names.constant k) (us.map (level names)))
        (params.map (term names index) ++ ConLeche.etaProjs (names.constant c) (term names index a) nf) := by
  sorry

-- Fire instantiates the RHS and applies the prefix, fields and tail.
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

-- QuotientIndAgreement maps the induction pin to the basis name Quot.ind.
-- The redex always denotes the proof point. Its value equality is vacuous; the content is
-- frame and free-variable preservation.
theorem quotientIndSound (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (pin : QuotientIndAgreement source names)
    (index : Nat → Nat) (depth : Nat) (e out : Expr)
    (h : QuotientRows.Reduction source (Core.Recursive.Red (Recursive.Base source)) (Core.Recursive.DefEq (Recursive.Base source)) .ind e out) :
    ConLeche.Model.Rules.RedSem m.M φ depth (term names index e) (term names index out) := by sorry

-- The current proof builds a model with Eq and the required quotient declarations
-- and exhibits a reduction through the Quot.ind row.
theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.quotEnv RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Reduction Examples.quotEnv (Core.Recursive.Red (Recursive.Base Examples.quotEnv)) (Core.Recursive.DefEq (Recursive.Base Examples.quotEnv)) .ind
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) ∧
      (∀ ds : RecursorRows.Declarations, Recursive.Full Examples.quotEnv ds
        (.red Examples.quotIndCall (.app Examples.identity Examples.typeSort))) := by sorry

-- Types and reducts preserve availability and the order of variables in annotations.
theorem scopePreservation (env : Environment) (available : Nat → Prop) :
    (∀ e t, Core.Recursive.Red (Recursive.Base env) e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Core.Recursive.Check (Recursive.Base env) e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Core.Recursive.Infer (Recursive.Base env) e t → Scoped available e → Scoped available t) := by sorry

-- Reindexing the source terms preserves the four judgments.
theorem reindexDerivations (env : Environment) (r : Reindexing) :
    (∀ a b, Core.Recursive.Red (Recursive.Base env) a b → Core.Recursive.Red (Recursive.Base env) (reindex r.index a) (reindex r.index b)) ∧
    (∀ a b mode, Core.Recursive.DefEq (Recursive.Base env) a b mode → Scoped r.available a → Scoped r.available b →
      Core.Recursive.DefEq (Recursive.Base env) (reindex r.index a) (reindex r.index b) mode) ∧
    (∀ a t, Core.Recursive.Check (Recursive.Base env) a t → Scoped r.available a → Core.Recursive.Check (Recursive.Base env) (reindex r.index a) (reindex r.index t)) ∧
    (∀ a t, Core.Recursive.Infer (Recursive.Base env) a t → Scoped r.available a → Core.Recursive.Infer (Recursive.Base env) (reindex r.index a) (reindex r.index t)) := by sorry

-- An application consumes a conversion through a universe-zero Quot.lift and beta.
theorem quotientConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (ds : RecursorRows.Declarations),
      let s := Examples.Lift.source
      let n := Examples.Lift.names
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      let call := Examples.Lift.typedCall
      let p := Examples.Lift.carrier
      let app := Expr.app (.fvar 4 (.pi p (.sort .zero))) (.fvar 3 call)
      Recursive.Full s ds (.red call (.app Examples.Lift.fn Examples.Lift.proofArg)) ∧
      Recursive.Full s ds (.defeq call p true) ∧ StoreScoped (fun i => i < 5) app ∧
      Recursive.Full s ds (.check app (.sort .zero)) := by sorry

-- One model supports the representative check at zero and the positivity branch at successor zero.
theorem quotientLiftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.Lift.source RecursorRows.emptyDeclarations Examples.Lift.names env ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.checkedCall
        (.app Examples.Lift.fn Examples.Lift.proofArg) ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.positiveCall Examples.Lift.reduct := by sorry

-- At universe zero the untyped lift row violates RedSem. Its redex is ill-typed in Lean:
-- the representative Prop lies outside the carrier P, and p : P has the wrong coherence type.
-- The third conjunct excludes a representative check with conversion in either mode in the
-- strengthened base fragment. Soundness for this row needs a typing premise on the representative
-- or equivalent evidence. This is a counterexample to untyped reduction, not a derivation
-- of a false closed typing judgment by the circuit.
theorem quotientLiftCounterexample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.Lift.source Examples.Lift.names env ∧
      StoreScoped (fun i => i < 2) Examples.Lift.call ∧
      (∀ t mode, Core.Recursive.Check (Recursive.Base Examples.Lift.source) Examples.propSort t →
        ¬(t = Examples.Lift.carrier ∨ Core.Recursive.DefEq (Recursive.Base Examples.Lift.source) t Examples.Lift.carrier mode)) ∧
      QuotientRows.Reduction Examples.Lift.source (Core.Recursive.Red (Recursive.Base Examples.Lift.source))
        (Core.Recursive.DefEq (Recursive.Base Examples.Lift.source)) .lift Examples.Lift.call Examples.Lift.reduct ∧
      ¬ConLeche.Model.Rules.RedSem m.M (fun _ => 0) 2
        (term Examples.Lift.names id Examples.Lift.call) (term Examples.Lift.names id Examples.Lift.reduct) := by sorry

-- Store validity and bound-variable closure establish Frame under reindexing.
theorem storeFrame (names : Names) (r : Reindexing) (e : Expr)
    (valid : StoreScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) := by
  sorry

-- Replacing the constructor major by an open Nat variable activates a stuck guard.
theorem recursorGuardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 0 = ConLeche.natName ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      let nat := Expr.const 0 []
      let call := [Expr.lam nat nat, .const 1 [], Expr.lam nat (.lam nat (.bvar 0)), .fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesGuard source ds .many call true ∧ Recursive.Full source ds (.stuck call true) := by sorry

-- An installed structure recursor fires on the eta expansion of an open variable.
theorem recursorEtaWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let u := Expr.const 0 []
      let call := [Expr.lam u u,.const 1 [],.fvar 0 u].foldl Expr.app (.const 2 [.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .eta call out ∧ call ≠ out ∧
      Recursive.Full source ds (.red call out) ∧ Recursive.UsesStructure source ds .unit (.fvar 0 u) (.fvar 1 u) true ∧
      Recursive.Full source ds (.defeq (.fvar 0 u) (.fvar 1 u) true) := by sorry

-- Fire the installed Eq.rec at an open proof, with Eq.refl as the fabricated major.
theorem recursorKWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (args : List Expr) (ty out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 2 = ConLeche.eqName.str "rec" ∧
      names.constant 1 = ConLeche.eqReflName ∧ args.length = 5 ∧
      let call := (args ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [.succ .zero,.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .k call out ∧ call ≠ out ∧
      Recursive.UsesGuard source ds .opaqueHead call true ∧ Recursive.Full source ds (.stuck call true) ∧ Recursive.Full source ds (.red call out) := by sorry

-- Fire the zero rule of the installed Nat.rec with a constant Nat motive.
theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 1 = ConLeche.natZeroName ∧
      let nat := Expr.const 0 []
      let zero := Expr.const 1 []
      let call := [Expr.lam nat nat, zero, Expr.lam nat (.lam nat (.bvar 0)), zero].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesIota source ds .ordinary call out ∧ call ≠ out ∧ Recursive.Full source ds (.red call out) := by sorry

-- At the installed successor, the nonliteral major must use the NatSafe branch.
theorem recursorSuccessorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 2 = ConLeche.natSuccName ∧ source.natOpClass 2 = 15 ∧
      let nat := Expr.const 0 []
      let major := Expr.app (.const 2 []) (.fvar 0 nat)
      let call := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),major].foldl
        Expr.app (.const 3 [.succ .zero])
      let pred := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),.fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesIota source ds .succ call out ∧ call ≠ out ∧
        Recursive.Full source ds (.red call pred) ∧ Recursive.Full source ds (.defeq call pred true) := by sorry

-- One declaration stream supplies data projections, structure eta, both string reductions,
-- and checked conversions through the indexed Acc and class-like NatDefault recursors.
-- The two projected proposition values distinguish the constructor applications in the chosen model.
theorem dataStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env)
      (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements s ds n env ∧
      (∀ nm ∈ [ConLeche.natName,ConLeche.eqName,ConLeche.listName,ConLeche.charName,
        ConLeche.stringName,n.constant 9,n.constant 10,n.constant 12,n.constant 13,n.constant 14,
        n.constant 15,n.constant 16,n.constant 17], (env.find? nm).isSome = true) ∧
      n.constant 0 = ConLeche.stringName ∧ n.constant 1 = ConLeche.stringOfListName ∧
      n.constant 8 = ConLeche.stringName.str "rec" ∧
      n.constant 12 = ConLeche.Name.anonymous.str "Acc" ∧ n.constant 13 = (n.constant 12).str "intro" ∧
      n.constant 14 = (n.constant 12).str "rec" ∧ n.constant 15 = ConLeche.Name.anonymous.str "NatDefault" ∧
      n.constant 16 = (n.constant 15).str "mk" ∧ n.constant 17 = (n.constant 15).str "rec" ∧
      let prop := Expr.sort .zero
      let pp := Expr.app (.app (.const 9 []) prop) prop
      let x := Expr.fvar 0 pp
      let y := Expr.fvar 1 (.app (.app (.const 9 []) pp) prop)
      let ctor := [prop,prop,.proj 9 0 x,.proj 9 1 x].foldl Expr.app (.const 10 [])
      let field := Expr.app (.const 7 [.zero]) (.const 4 [])
      let chars := Examples.charCons 'λ' Examples.charNil
      let stringCall := [Expr.lam (.const 0 []) field,Expr.lam field (.bvar 0),.strLit "λ"].foldl Expr.app
        (.const 8 [.succ .zero])
      StoreScoped (fun i => i < 2) x ∧ StoreScoped (fun i => i < 2) y ∧
      StoreScoped (fun i => i < 2) (.lam pp (.proj 9 1 (.bvar 0))) ∧
      StoreScoped (fun i => i < 2) ctor ∧ StoreScoped (fun _ => False) (.proj 0 0 (.strLit "λ")) ∧
      StoreScoped (fun _ => False) stringCall ∧
      Recursive.Full s ds (.check (.proj 9 1 x) prop) ∧
      Recursive.Full s ds (.check (.proj 9 0 (.proj 9 0 y)) prop) ∧
      Recursive.Full s ds (.check (.lam pp (.proj 9 1 (.bvar 0))) (.pi pp prop)) ∧
      Recursive.UsesStructure s ds .struct x ctor true ∧ Recursive.Full s ds (.defeq x ctor true) ∧
      Recursive.UsesProjection s ds .string (.proj 0 0 (.strLit "λ")) chars ∧
      Recursive.Full s ds (.red (.proj 0 0 (.strLit "λ")) chars) ∧
      (∃ out, Recursive.UsesIota s ds .string stringCall out) ∧
      Recursive.Full s ds (.red stringCall chars) ∧
      let u := Level.succ .zero
      let v := Level.succ u
      let alpha := Expr.fvar 0 (.sort u)
      let rel := Expr.fvar 1 (.pi alpha (.pi alpha prop))
      let idx := Expr.fvar 2 alpha
      let fam := fun y => [alpha,rel,y].foldl Expr.app (.const 12 [u])
      let below := fun y => Expr.pi alpha (.pi (.app (.app rel (.bvar 0)) y) (fam (.bvar 1)))
      let h := Expr.fvar 3 (below idx)
      let major := [alpha,rel,idx,h].foldl Expr.app (.const 13 [u])
      let motive := Expr.lam alpha (.lam (fam (.bvar 0)) (.sort u))
      let minor := Expr.lam alpha (.lam (below (.bvar 1)) (.lam
        (.pi alpha (.pi (.app (.app rel (.bvar 0)) (.bvar 2)) (.sort u))) prop))
      let accCall := [alpha,rel,motive,minor,idx,major].foldl Expr.app (.const 14 [v,u])
      let nat := Expr.const 6 []
      let clsMajor := Expr.app (.const 16 []) (.fvar 0 nat)
      let clsCall := [Expr.lam (.const 15 []) (.sort u),Expr.lam nat prop,clsMajor].foldl Expr.app (.const 17 [v])
      let consume := fun e => Expr.app (.fvar 5 (.pi prop prop)) (.fvar 4 e)
      Recursive.Full s ds (.red accCall prop) ∧ Recursive.Full s ds (.red clsCall prop) ∧
      StoreScoped (fun i => i < 6) (consume accCall) ∧ StoreScoped (fun i => i < 6) (consume clsCall) ∧
      Recursive.Full s ds (.check (consume accCall) prop) ∧ Recursive.Full s ds (.check (consume clsCall) prop) ∧
      let U := (ConLeche.SetTheory.univ 0 : V)
      ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.unitSet] ≠
        ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.empty] := by sorry

-- An indexed Acc constructor and its recursor have different index syntax. The
-- two-argument primitive-delta row supplies their comparison only at regular mode.
theorem regularIndexWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 6 = ConLeche.natName ∧ n.constant 12 = ConLeche.Name.anonymous.str "Acc" ∧
      n.constant 13 = (n.constant 12).str "intro" ∧ n.constant 14 = (n.constant 12).str "rec" ∧
      n.constant 20 = ConLeche.natAddName ∧ s.natOpClass 20 = 1 ∧ s.constValue 20 (.const 21 []) 1 ∧
      let nat := Expr.const 6 []
      let x := Expr.fvar 0 nat
      let y := Expr.fvar 1 nat
      let left := [x,y].foldl Expr.app (.const 20 [])
      let right := [x,y].foldl Expr.app (.const 21 [])
      let u := Level.succ .zero
      let relation := Expr.fvar 2 (.pi nat (.pi nat (.sort .zero)))
      let fam := fun z => [nat,relation,z].foldl Expr.app (.const 12 [u])
      let below := Expr.pi nat (.pi (.app (.app relation (.bvar 0)) left) (fam (.bvar 1)))
      let major := [nat,relation,left,.fvar 3 below].foldl Expr.app (.const 13 [u])
      left ≠ right ∧ Recursive.Full s ds (.defeq left right false) ∧
      (∀ strict : Bool, ([x,y].length = 2 → strict = false) → ¬ DefEqOutput left right strict true) ∧
      ∃ (motive minor out : Expr),
        let call := [nat,relation,motive,minor,right,major].foldl Expr.app (.const 14 [.succ u,u])
        let use := Expr.app (.fvar 5 (.pi (.sort .zero) (.sort .zero))) (.fvar 4 call)
        Recursive.UsesIota s ds .ordinary call out ∧ Recursive.Full s ds (.red call (.sort .zero)) ∧
        StoreScoped (fun i => i < 6) use ∧ Recursive.Full s ds (.check use (.sort .zero)) := by sorry

-- And.rec eliminates into Type, the result is Prop itself, and the second proof field projects.
theorem andEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 0 = ConLeche.andName ∧ n.constant 1 = ConLeche.andIntroName ∧ n.constant 2 = ConLeche.andRecName ∧
      let prop := Expr.sort .zero
      let a := Expr.fvar 0 prop
      let b := Expr.fvar 1 prop
      let l := Expr.fvar 2 a
      let r := Expr.fvar 3 b
      let family := Expr.app (.app (.const 0 []) a) b
      let x := Expr.fvar 4 family
      let major := [a,b,l,r].foldl Expr.app (.const 1 [])
      let pre := [a,b,Expr.lam family (.sort (.succ .zero)),Expr.lam a (.lam b prop)]
      let recHead := Expr.const 2 [.succ (.succ .zero)]
      Recursive.Full s ds (.red ((pre ++ [major]).foldl Expr.app recHead) prop) ∧
      Recursive.Full s ds (.check (.proj 0 1 x) b) ∧
      let stuckCall := (pre ++ [x]).foldl Expr.app recHead
      let wrapped := Expr.app (.lam a stuckCall) l
      let app := Expr.app (.fvar 6 (.pi stuckCall prop)) (.fvar 5 wrapped)
      Recursive.UsesGuard s ds .one stuckCall true ∧ Recursive.Full s ds (.stuck stuckCall true) ∧ Recursive.Full s ds (.defeq wrapped stuckCall true) ∧
      StoreScoped (fun i => i < 7) app ∧ Recursive.Full s ds (.check app prop) := by sorry

-- Reducing Nat.rec and its beta redexes exposes the function type needed by Check.
theorem recursorConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      n.constant 3 = ConLeche.natName.str "rec" ∧
      n.constant 1 = ConLeche.natZeroName ∧ n.constant 0 = ConLeche.natName ∧
      let nat := Expr.const 0 []
      let field := Expr.pi nat nat
      let args := [Expr.lam nat (.sort (.succ .zero)),field,Expr.lam nat (.lam (.sort (.succ .zero)) (.bvar 0)),.const 1 []]
      let call := args.foldl Expr.app (.const 3 [.succ (.succ .zero)])
      let app := Expr.app (.fvar 0 call) (.fvar 1 nat)
      let zero := Expr.const 1 []
      let inner := [Expr.lam nat nat,zero,Expr.lam nat (.lam nat (.bvar 0)),zero].foldl Expr.app (.const 3 [.succ .zero])
      let nested := (args.take 3 ++ [inner]).foldl Expr.app (.const 3 [.succ (.succ .zero)])
      Recursive.Full s ds (.red inner zero) ∧ Recursive.Full s ds (.red nested field) ∧
      ∃ mid, call ≠ mid ∧ mid ≠ field ∧ Recursive.Full s ds (.red call mid) ∧
        Recursive.Full s ds (.red mid field) ∧ Recursive.Full s ds (.defeq call field true) ∧
        StoreScoped (fun i => i < 2) app ∧ Recursive.Full s ds (.check app nat) := by sorry

-- The auxiliary universe judgments hold independently of any environment or model.
theorem universeSupport (names : Names) (φ : ConLeche.Name → Nat) : UniverseSupport names φ := by sorry

-- The typed String former participates in full checking before String.ofList is installed.
theorem stringPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.stringAddress 0 = some .stringType ∧ s.constType 0 0 Examples.typeSort 1 ∧
      n.constant 0 = ConLeche.stringName ∧ env.find? ConLeche.stringName =
        some (.indInfo ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.stringOfListName = none ∧
      Checked.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by sorry

-- The typed Nat former participates in full checking before either constructor is installed.
theorem natPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.natAddress 0 = true ∧ s.constType 0 0 Examples.typeSort 1 ∧ n.constant 0 = ConLeche.natName ∧
      env.find? ConLeche.natName = some (.indInfo ⟨ConLeche.natName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.natZeroName = none ∧ env.find? ConLeche.natSuccName = none ∧
      Checked.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by sorry

-- One model supports delta, inference, a typed lambda, unequal opened bodies and an open checked term.
theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      Checked.Red source RecursorRows.emptyDeclarations (.const 0 []) (.sort .zero) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Checked.Infer source RecursorRows.emptyDeclarations (.const 0 []) (.sort (.succ .zero)) ∧
      Checked.DefEq source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Checked.Check source RecursorRows.emptyDeclarations (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      StoreScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) := by sorry

-- One model satisfies both environment agreements, distinguishes the Boolean values,
-- and supports derivations for carry addition, a false comparison, successor packing
-- and a delta fallback. The binary classes witnessed are 1 and 8. The current proof
-- stores Nat.beq and the Bool declarations as axioms, which con-leche's checker would
-- reject at those names, and interprets the helper to which Nat.add unfolds as addition.
theorem primitiveOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.primitiveEnv RecursorRows.emptyDeclarations names env ∧ Recursive.Agreements Examples.fallbackEnv RecursorRows.emptyDeclarations names env ∧
      Checked.Red Examples.fallbackEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by sorry

-- The source and model environments satisfy EnvironmentAgreement, and the typed
-- class-4 slot names a stored Nat.div. The source reduces 7 / 2 to 3, and the
-- model's function gives the same value. The statement asserts neither RulesInputs
-- nor checker admission.
theorem divisionOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
      (slot provider : Nat) (ty : Expr),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Checked.Red source RecursorRows.emptyDeclarations (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
      ConLeche.SetTheory.app (ConLeche.SetTheory.app (m.M (names.constant slot) [])
        (ConLeche.SetTheory.vnat 7)) (ConLeche.SetTheory.vnat 2) = ConLeche.SetTheory.vnat 3 := by sorry

-- The installed Nat basis supports both typing grades, zero expansion and successor packing.
theorem naturalLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.natLit 16777216) (.const 0 []) ∧ Checked.Infer source RecursorRows.emptyDeclarations (.natLit 0) (.const 0 []) ∧
      Checked.Red source RecursorRows.emptyDeclarations (.natLit 0) (.const 1 []) ∧ Checked.Red source RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by sorry

-- The witness gives package lookup, literal typing and expansion. The current proof
-- extends the Nat basis with seven axioms with trivial values, so all strings denote
-- the same value in that model.
theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.strLit "λ") (.const 0 []) ∧
      ∃ arg, Checked.DefEq source RecursorRows.emptyDeclarations (.strLit "λ") (.app (.const 1 []) arg) true := by sorry

-- A declaration of type ∀ P : Prop, P would require a member of the empty set.
theorem noModelUniversalConstant (V : Type _) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (name : ConLeche.Name) (ci : ConLeche.ConstantInfo) (found : env.find? name = some ci)
    (type : ci.toConstantVal.type = .forallE (.sort .zero) (.bvar 0)) :
    ¬Nonempty (ConLeche.Model.EnvModel V env) := by
  sorry

-- Two separate axiom providers and a definition whose body is the first axiom.
-- The definition still unfolds after the second axiom provider is removed.
theorem localityWitness :
    ∃ (s : Environment) (keep : Nat → Prop),
      s.kind 0 = .axiomSlot ∧ s.kind 1 = .axiomSlot ∧ s.kind 2 = .definition ∧
      s.constType 0 0 (.sort .zero) 1 ∧ s.constType 1 0 (.sort .zero) 2 ∧
      s.constType 2 0 (.sort .zero) 3 ∧ s.constValue 2 (.const 0 []) 3 ∧
      keep 0 ∧ ¬keep 1 ∧ keep 2 ∧ Locality.Closed s RecursorRows.emptyDeclarations keep ∧
      (∀ n t p, ¬(Locality.source s keep).constType 1 n t p) ∧
      Checked.Red s RecursorRows.emptyDeclarations (.const 2 []) (.const 0 []) ∧
      Checked.Red (Locality.source s keep) (Locality.tables RecursorRows.emptyDeclarations keep)
        (.const 2 []) (.const 0 []) := by
  sorry

-- The zero literal has empty syntactic support. Even keeping its reported type
-- cannot replay strengthened Check if the zero constructor provider is dropped.
theorem literalLocalityCounterexample :
    let s := Examples.natConstructorEnv
    let ds := RecursorRows.emptyDeclarations
    let e := Expr.natLit 0
    let t := Expr.const 0 []
    let keep := fun c : Nat => c ≠ 1
    Locality.Kept keep e ∧ Locality.Kept keep t ∧
      s.natCtorAddress 1 = some false ∧ s.constType 1 0 t 1 ∧
      Checked.Check s ds e t ∧ ¬Checked.Check (Locality.source s keep) (Locality.tables ds keep) e t ∧
      Circuit.Check s ds e t ∧ ¬Circuit.Check (Locality.source s (fun _ => False))
        (Locality.tables ds (fun _ => False)) e t := by
  sorry

-- The Nat package can type a literal while an ineligible String pin is outside
-- the slice. The same source fails the sufficient source-wide pin condition.
theorem pinLocalityWitness :
    ∃ (s : Environment) (keep : Nat → Prop) (eligible : Nat → Bool),
      Locality.Closed (Locality.pinSource s eligible) RecursorRows.emptyDeclarations keep ∧
      (∀ c, eligible c = true → keep c) ∧
      s.stringAddress 3 = some .stringType ∧ s.constType 3 0 (.sort (.succ .zero)) 2 ∧
      ¬keep 3 ∧ ¬Locality.ClosedBase s keep ∧
      Circuit.Check s RecursorRows.emptyDeclarations (.strLit "") (.const 3 []) ∧
      ¬Locality.PinTree false s RecursorRows.emptyDeclarations eligible (.check (.strLit "") (.const 3 [])) ∧
      Locality.PinTree true s RecursorRows.emptyDeclarations eligible (.check (.natLit 0) (.const 0 [])) ∧
      Checked.Check (Locality.source s keep) (Locality.tables RecursorRows.emptyDeclarations keep)
        (.natLit 0) (.const 0 []) ∧
      Locality.PinTree false s RecursorRows.emptyDeclarations (fun _ => false)
        (.red (.app (.const 2 []) (.natLit 1)) (.natLit 2)) := by
  sorry

-- Two declaration blocks have distinct constructor and recursor publications.
-- The first recursor still fires after the second block is removed.
theorem recursorLocalityWitness :
    ∃ (s : Environment) (ds : RecursorRows.Declarations),
      let keep := fun c : Nat => c < 11
      let major := Expr.app (.const 9 []) Examples.propSort
      let call := Expr.app (.app (.const 8 []) Examples.typeSort) major
      let out := Expr.app (.app Examples.identity Examples.typeSort) Examples.propSort
      Locality.Closed s ds keep ∧
      ds.ctorOf 9 10 0 ∧ ds.recItem 8 0 1 9 Examples.identity ∧
      ds.ctorOf 11 12 0 ∧ ds.recItem 13 0 1 11 Examples.identity ∧
      ¬(Locality.tables ds keep).ctorOf 11 12 0 ∧
      ¬(Locality.tables ds keep).recItem 13 0 1 11 Examples.identity ∧
      Core.Recursive.Rooted (Core.Recursive.FullRow s ds) (fun inputs =>
        RecursorRows.ReductionAt s ds (Core.Recursive.iotaBuses ds inputs (fun _ _ => True)) .ordinary call out) ∧
      Circuit.Red (Locality.source s keep) (Locality.tables ds keep) call out := by
  sorry

-- One installed structure supports field reduction, both typing grades and eta.
theorem projectionStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let t := Expr.pi Examples.propSort (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 (.const 10 [])
      let x := Expr.fvar 0 t
      let p := Expr.proj 10 0 a
      let b := Expr.app (.const 9 []) p
      Recursive.UsesProjection source ds .field (.proj 10 0 (.app (.const 9 []) x)) x ∧
      Recursive.Full source ds (.red (.proj 10 0 (.app (.const 9 []) x)) x) ∧
      (∀ full : Bool, Recursive.UsesProjectionTyping source ds full 10 0 a t ∧
        Recursive.Full source ds (if full then .check p t else .infer p t)) ∧
      Recursive.UsesStructure source ds .struct a b true ∧ Recursive.Full source ds (.defeq a b true) := by sorry

end VLean.CoreSoundness
