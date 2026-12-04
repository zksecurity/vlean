/-
The proof of soundness follows the finite strengthened derivation. The
projection and structure cases use the installed table and its field
bodies. The general constructor certificate follows the generated recursor
and constructor telescopes. The positive former gives a shorter case.
The existing typing and equality rows then consume the same IORelN,
denotation and frame facts as the base rules.

The literal prefix witnesses use the Nat and String formers before
their support declarations. The typing rule for a named constant does
not consult the corresponding package of literal pins.

Cost of the extra checks
On 19,635 Init certificates the recorder measured 181,266 firings. Extra rows
were 2.85% of emitted rows overall. All measured premises succeeded on Init and
on 2,250 fixture certificates. Focused examples forced regular mode for the
iota certificate's three comparisons; every added comparison can choose its own
mode. Existing row premises and output flags retain their circuit modes.
* defeq-lam: 5,346 firings produced 861,383 extra rows and 128,073 of 128,440
  additional uncached Check calls. 4,411 firings had equal binder domains and
  1,242 had differing body types. Proving unconditional equality for two syntactic
  lambdas could avoid repeated outer-binder checks.
* defeq-eta checks the whole body, including f in fun x => f x.
* Ordinary iota used the positive-family route in 86,092 of 86,099 firings.
  The constructor route instantiates and walks two telescopes, checking every
  argument including proofs. The recorder emits ordinary iota for an Eq.refl
  major. Using red-iota-k for eligible K recursors can avoid those walks.

Required circuit change for pinLocality: check the empty set at the following
implicit ConstType reads, using the slot already selected by the address lookup.
* red-nat-zero and red-nat-succ: the output constructor. The Nat beq/ble rows:
  the Bool result constructor.
* check/infer-nat and check/infer-string: the result type pin. The strengthened
  Nat typing rows additionally read zero and succ; the strengthened string rows
  additionally read zero, succ, ofList, listNil, listCons and charOfNat.
* string-expand: ofList. string-list-nil: listNil and charType. Each
  string-list-cons step: listCons, charType and charOfNat.
* red-nat-succ-lit: the strengthened packing check reads zero. Its explicit
  successor head, the explicit ofList operand in defeq-string and ordinary reads
  of a named constant already obtain their support from the operand.
All these reads have arity zero except List.nil and List.cons at arity one.

Catalog accounting. Core reachability counts shared premises once.
The 81 semantic conclusions comprise 34 Red, 14 DefEq and ten each of
Check and Infer from BaseRow, four projection rules, two structure comparisons,
five iota rules and two quotient reductions. The 13 additional level cases are
three Zero, two LevelParams and eight geq cases. Natural arithmetic's separate
challenge overlaps core premise coverage.

PointStep represents adm-{axiom,def,thm,opaque}. QuotientStep represents
adm-quot-{type,mk,lift,ind}. The 37 names reached only through the family witness
include five open-tele and annotation cases and 17 cases of IndMember, Occurs,
LocalsAfter, ClosePi, CloseLam and LamTail. The other 15 plain-family term cases
correspond to adm-empty, adm-direct, adm-direct-prop, adm-family-type, adm-family,
family-ctor, ctor-parent, ctor-field, the three family-fields cases,
family-hyps-{nil,plain} and recursor-{rule,direct-rule}. This count treats the
combined term checks and publications as coverage only within FamilyStep's scope.
The 22 structural cases beyond those and PiTail remain as Lean rules without a
challenge reaching them. These are IndArgs, IndApp, Concat, Apps, LamPrefix,
BvarApp, ArrayReverse, ArrayOccurs and Uniform.

The 70 remaining names have no Lean rule. They are the 54 nested-* names,
adm-nested-block, block-type, template-absent-{nil,step}, adm-family-block,
family-hyps-{rec,erased}, inductive-interfaces, admission-span, contains-{nil,snoc},
scope-clear, and digest, ldigest, bldigest and ladigest.

-/
import Proof.CoreSoundness.LocalDataWitness
import Proof.CoreSoundness.LocalWitness
import Proof.CoreSoundness.FamilyEquivalence
import Proof.CoreSoundness.LargeElimination
import Proof.CoreSoundness.PrefixModel
import Proof.CoreSoundness.FamilyEmbedding
import Proof.CoreSoundness.Agreements
import Proof.CoreSoundness.PairWitness
import Proof.CoreSoundness.PairValue
import Proof.CoreSoundness.StringRowsWitness
import Proof.CoreSoundness.GuardConversion
import Proof.CoreSoundness.QuotientConversion
import Proof.CoreSoundness.AndModel
import Proof.CoreSoundness.RecursorConversion
import Proof.CoreSoundness.ConversionWitness
import Proof.CoreSoundness.RecursiveSound
import Proof.CoreSoundness.EtaWitness
import Proof.CoreSoundness.KWitness
import Proof.CoreSoundness.ProjectionTyping
import Spec.CoreSoundness.LevelEvaluation
import Proof.CoreSoundness.RecursorGuard
import Proof.CoreSoundness.Iota
import Proof.CoreSoundness.IotaWitness
import Proof.CoreSoundness.StructureEquality
import Proof.CoreSoundness.ProjectionReduction
import Proof.CoreSoundness.StructureModel
import Proof.CoreSoundness.LiftReduction
import Proof.CoreSoundness.DivisionWitness
import Proof.CoreSoundness.Quotient
import Proof.CoreSoundness.QuotientWitness
import Proof.CoreSoundness.Recursor
import Proof.CoreSoundness.Structure
import Proof.CoreSoundness.Projection
import Proof.CoreSoundness.Frame
import Proof.CoreSoundness.Derivations
import Proof.CoreSoundness.ReindexDerivations
import Proof.CoreSoundness.Witness
import Proof.CoreSoundness.LiteralWitness
import Proof.CoreSoundness.StringWitness

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core ConLeche.SetTheory

theorem levelNormalization (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : LNorm u v) : (level names u).eval φ = (level names v).eval φ := by
  simpa only [readLevel] using normValue (fun i => φ (names.levelParam i)) h

theorem levelComparison (names : Names) (φ : ConLeche.Name → Nat) (u v : Level)
    (h : Leq u v) : (level names u).eval φ ≤ (level names v).eval φ := by
  simpa only [readLevel] using leqValue (fun i => φ (names.levelParam i)) h

theorem levelArrayEquality (names : Names) (φ : ConLeche.Name → Nat) (us vs : List Level)
    (h : LevelEqArray us vs) :
    (us.map (level names)).map (ConLeche.Level.eval φ) =
      (vs.map (level names)).map (ConLeche.Level.eval φ) := by
  simpa only [List.map_map, Function.comp_def, readLevel] using arrayValue (fun i => φ (names.levelParam i)) h

theorem instantiateUniverses (names : Names) (φ : ConLeche.Name → Nat)
    (ps : List ConLeche.Name) (us : List Level) (nodup : ps.Nodup) (arity : us.length = ps.length)
    (e out : Expr) (h : LInstS e us out) :
    atAssignment φ (term names id out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) :=
  universeAgreement names φ ps us nodup arity e out h

theorem instantiate (names : Names) (index : Nat → Nat) (e out : Expr) (xs : List Expr)
    (k : Nat) (h : Inst e xs k out) : term names index out =
      (term names index e).instantiateList (xs.map (term names index)) k :=
  substitutionAgreement names index e out xs k h

theorem abstractBinder (names : Names) (d k : Nat) (e a out : Expr)
    (h : Abs e [.fvar d a] d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstract1 d k :=
  singletonAbstraction names d k e a out h bound

theorem abstractBinders (names : Names) (d k : Nat) (e out : Expr) (xs : List Expr)
    (h : Abs e xs d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstractRange d xs.length k :=
  rangeAbstraction names d k e out xs h bound

theorem applicationSpine (names : Names) (index : Nat → Nat) (e head : Expr) (xs : List Expr)
    (h : Spine e head xs) : (term names index e).getAppFn = term names index head ∧
      (term names index e).getAppArgs = xs.map (term names index) :=
  spineAgreement names index e head xs h

theorem instantiateUniversesPlain (names : Names) (index : Nat → Nat) (params : List ConLeche.Name)
    (us : List Level) (distinct : params.Nodup) (arity : us.length = params.length)
    (e out : Expr) (h : LInst e us out) :
    term names index out =
      (term (declarationNames names params) id e).instantiateLevelParams params (us.map (level names)) :=
  plainView names index params us distinct arity h

theorem projectionCursor (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x t : Expr) (prop : Bool) (args : List Expr) (out : Expr)
    (h : ProjectionRows.Cursor infer red c x np prop t args out) :
    ConLeche.piResidual (term names index t) (args.map (term names index)) = some (term names index out) :=
  cursorResidual names index h

theorem projectionResult (names : Names) (index : Nat → Nat) (infer red : Expr → Expr → Prop)
    (c np : Nat) (x family t out : Expr) (args : List Expr)
    (h : ProjectionRows.Result infer red c x family t args np out) :
    ∃ b, ConLeche.piResidual (term names index t) (args.map (term names index)) =
      some (.forallE (term names index out) b) :=
  resultResidual names index h

theorem exactEtaFields (names : Names) (index : Nat → Nat) (eq : Expr → Expr → Bool → Prop)
    (c : Nat) (a : Expr) (fields : List Expr) (h : StructureRows.EtaFields eq c a true fields) :
    fields.map (term names index) = ConLeche.etaProjs (names.constant c) (term names index a) fields.length :=
  StructureProof.exactFields names index h

theorem etaFieldValues (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing)
    (c : Nat) (a : Expr) (exactFields : Bool) (fields : List Expr)
    (h : StructureRows.EtaFields (Core.Recursive.DefEq (Recursive.Base source)) c a exactFields fields)
    (subject : Scoped r.available a) (fieldScope : ∀ f ∈ fields, Scoped r.available f) :
    ConLeche.Model.Rules.DefEqListSem m.M φ r.depth (fields.map (term names r.index))
      (ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length) := by
  simp only [Recursive.baseDefEq] at h
  exact StructureProof.fieldValues m φ facts r h subject fieldScope

theorem etaMajorConstructor (names : Names) (index : Nat → Nat) (ds : ProjectionRows.Declarations)
    (eq : Expr → Expr → Bool → Prop) (infer red : Expr → Expr → Prop) (a b : Expr)
    (h : StructureRows.EtaMajor ds eq infer red a b) :
    ∃ (c k : Nat) (us : List Level) (params : List Expr) (nf : Nat), ds.ctorOf k c 0 ∧
      ds.indData c params.length 0 1 0 ∧ (∃ q, ds.ctorData k params.length nf q) ∧
      term names index b = ConLeche.Expr.mkAppN (.const (names.constant k) (us.map (level names)))
        (params.map (term names index) ++ ConLeche.etaProjs (names.constant c) (term names index a) nf) :=
  StructureProof.majorConstructor names index h

theorem recursorApplication (names : Names) (index : Nat → Nat) (φ : ConLeche.Name → Nat)
    (ds : RecursorRows.Declarations) (w : RecursorRows.Row) (out : Expr)
    (params : List ConLeche.Name) (distinct : params.Nodup) (arity : w.levels.length = params.length)
    (h : RecursorRows.Fire ds w out) :
    atAssignment φ (term names index out) =
      atAssignment φ (ConLeche.Expr.mkAppN
        ((term (declarationNames names params) id w.rhs).instantiateLevelParams params
          (w.levels.map (level names)))
        ((w.prefix ++ w.fields ++ w.tail).map (term names index))) :=
  RecursorProof.application names index φ ds w out params distinct arity h

theorem quotientIndSound (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (pin : QuotientIndAgreement source names)
    (index : Nat → Nat) (depth : Nat) (e out : Expr)
    (h : QuotientRows.Reduction source (Core.Recursive.Red (Recursive.Base source)) (Core.Recursive.DefEq (Recursive.Base source)) .ind e out) :
    ConLeche.Model.Rules.RedSem m.M φ depth (term names index e) (term names index out) := by
  simp only [Recursive.baseRed,Recursive.baseDefEq] at h
  exact QuotientProof.indSound m φ facts pin index depth h

theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.quotEnv RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Reduction Examples.quotEnv (Core.Recursive.Red (Recursive.Base Examples.quotEnv)) (Core.Recursive.DefEq (Recursive.Base Examples.quotEnv)) .ind
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) ∧
      (∀ ds : RecursorRows.Declarations, Recursive.Full Examples.quotEnv ds
        (.red Examples.quotIndCall (.app Examples.identity Examples.typeSort))) := by
  obtain ⟨names,env,m,ag,ql,ind,ops,h⟩ := QuotientWitness.witness V
  exact ⟨names,env,m,noFamilyRows ag (fun _ _ _ _ h => h.elim) ql ind,ops,by simpa only [Recursive.baseRed,Recursive.baseDefEq] using h,fun _ => Recursive.quotientIndFires h⟩

theorem restriction (source : Environment) (ds : RecursorRows.Declarations) (f : Core.Recursive.Fact)
    (h : Recursive.Full source ds f) : Core.Recursive.Full source ds f := Recursive.fullRestriction h

theorem scopePreservation (env : Environment) (available : Nat → Prop) :
    (∀ e t, Core.Recursive.Red (Recursive.Base env) e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Core.Recursive.Check (Recursive.Base env) e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Core.Recursive.Infer (Recursive.Base env) e t → Scoped available e → Scoped available t) := by
  simp only [Core.Recursive.Red,Core.Recursive.Check,Core.Recursive.Infer,Core.Recursive.DefEq,Recursive.Base,Recursive.strengthenedBase_iff,Recursive.legacy,if_true] at *
  exact ⟨fun _ _ h => redScope h,fun _ _ h => checkScope h available,fun _ _ h => inferScope h available⟩

theorem reindexDerivations (env : Environment) (r : Reindexing) :
    (∀ a b, Core.Recursive.Red (Recursive.Base env) a b → Core.Recursive.Red (Recursive.Base env) (reindex r.index a) (reindex r.index b)) ∧
    (∀ a b mode, Core.Recursive.DefEq (Recursive.Base env) a b mode → Scoped r.available a → Scoped r.available b →
      Core.Recursive.DefEq (Recursive.Base env) (reindex r.index a) (reindex r.index b) mode) ∧
    (∀ a t, Core.Recursive.Check (Recursive.Base env) a t → Scoped r.available a → Core.Recursive.Check (Recursive.Base env) (reindex r.index a) (reindex r.index t)) ∧
    (∀ a t, Core.Recursive.Infer (Recursive.Base env) a t → Scoped r.available a → Core.Recursive.Infer (Recursive.Base env) (reindex r.index a) (reindex r.index t)) := by
  simp only [Core.Recursive.Red,Core.Recursive.Check,Core.Recursive.Infer,Core.Recursive.DefEq,Recursive.Base,Recursive.strengthenedBase_iff,Recursive.legacy,if_true] at *
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ => Renaming.red r.index,fun _ _ _ h => Renaming.mapEq h w,fun _ _ h => Renaming.mapCheck h w,fun _ _ h => Renaming.mapInfer h w⟩

open ConLeche.SetTheory ConLeche.SetModel in
theorem quotientLiftAtProp (V : Type _) [ConLeche.SetTheory V] (v : Nat)
    (carrier relation codomain fn coherence major representative : V)
    (carrierType : carrier ∈ˢ (univ 0 : V)) (relationType : relation ∈ˢ relSpace V carrier)
    (codomainType : codomain ∈ˢ (univ v : V)) (fnType : fn ∈ˢ piV carrier (fun _ => codomain))
    (invariant : coherence ∈ˢ quotInvSpace V carrier relation fn)
    (majorType : major ∈ˢ quotSet 0 carrier relation) (checked : representative ∈ˢ carrier) :
    appList (quotLiftV V 0 v) [carrier, relation, codomain, fn, coherence, major] =
      app fn representative := by
  obtain ⟨a, _, rfl⟩ := quotClass_surj majorType
  simpa [quotClass] using ConLeche.Model.quotLiftV_fired carrierType relationType codomainType fnType invariant checked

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
      Recursive.Full s ds (.check app (.sort .zero)) := by
  obtain ⟨env,m,ag,ql,_,_⟩ := QuotientLift.checkedWitness V
  exact ⟨env,Recursive.QuotientConversion.ds,⟨m⟩,⟨ag,Recursive.QuotientConversion.projectionFacts,
    Recursive.QuotientConversion.bodyFacts,Recursive.QuotientConversion.structureFacts,
    Recursive.QuotientConversion.recFacts,Recursive.QuotientConversion.domainFacts,
    Recursive.QuotientConversion.kFacts,ql,Recursive.QuotientConversion.indFacts⟩,Recursive.QuotientConversion.fire,
    Recursive.QuotientConversion.equality,by
      simp [Examples.Lift.typedCall,Examples.Lift.respects,Examples.Lift.carrier,Examples.Lift.fn,Examples.Lift.relation,
        Examples.Lift.proofArg,Examples.propSort,StoreScoped,Expr.lbr,Expr.fvb],Recursive.QuotientConversion.checks⟩

-- One model supports the representative check at zero and the positivity branch at successor zero.
theorem quotientLiftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.Lift.source RecursorRows.emptyDeclarations Examples.Lift.names env ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.checkedCall
        (.app Examples.Lift.fn Examples.Lift.proofArg) ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.positiveCall Examples.Lift.reduct := by
  obtain ⟨env,m,ag,ql,a,b⟩ := QuotientLift.checkedWitness V
  exact ⟨env,m,noFamilyRows ag (fun _ _ _ _ h => h.elim) ql Recursive.QuotientConversion.indFacts,Recursive.liftBase a,Recursive.liftBase b⟩

theorem quotientLiftCounterexample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.Lift.source Examples.Lift.names env ∧
      StoreScoped (fun i => i < 2) Examples.Lift.call ∧
      (∀ t mode, Core.Recursive.Check (Recursive.Base Examples.Lift.source) Examples.propSort t →
        ¬(t = Examples.Lift.carrier ∨ Core.Recursive.DefEq (Recursive.Base Examples.Lift.source) t Examples.Lift.carrier mode)) ∧
      QuotientRows.Reduction Examples.Lift.source (Core.Recursive.Red (Recursive.Base Examples.Lift.source))
        (Core.Recursive.DefEq (Recursive.Base Examples.Lift.source)) .lift Examples.Lift.call Examples.Lift.reduct ∧
      ¬ConLeche.Model.Rules.RedSem m.M (fun _ => 0) 2
        (term Examples.Lift.names id Examples.Lift.call) (term Examples.Lift.names id Examples.Lift.reduct) := by
  simp only [Recursive.baseRed,Recursive.baseDefEq]
  simp only [Core.Recursive.Check,Core.Recursive.DefEq,Recursive.Base,Recursive.strengthenedBase_iff,Recursive.legacy,if_true]
  simpa only [Core.Recursive.Red,Core.Recursive.DefEq,Recursive.strengthenedBase_iff,Recursive.legacy,if_true] using QuotientLift.counterexample V

theorem storeFrame (names : Names) (r : Reindexing) (e : Expr)
    (valid : StoreScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) :=
  frameOfValidStore names r e valid closed

-- Replacing the constructor major by an open Nat variable activates a stuck guard.
theorem recursorGuardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 0 = ConLeche.natName ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      let nat := Expr.const 0 []
      let call := [Expr.lam nat nat, .const 1 [], Expr.lam nat (.lam nat (.bvar 0)), .fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesGuard source ds .many call true ∧ Recursive.Full source ds (.stuck call true) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,IotaWitness.manyUse,IotaWitness.manyUse.fires⟩

-- An installed structure recursor fires on the eta expansion of an open variable.
theorem recursorEtaWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let u := Expr.const 0 []
      let call := [Expr.lam u u,.const 1 [],.fvar 0 u].foldl Expr.app (.const 2 [.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .eta call out ∧ call ≠ out ∧
      Recursive.Full source ds (.red call out) ∧ Recursive.UsesStructure source ds .unit (.fvar 0 u) (.fvar 1 u) true ∧
      Recursive.Full source ds (.defeq (.fvar 0 u) (.fvar 1 u) true) := by
  exact ⟨_,_,_,_,_,EtaWitness.modeled V,EtaWitness.allAgreements,EtaWitness.callScope,Recursive.etaUsage EtaWitness.fires,
    (fun h => nomatch h),Recursive.etaFires EtaWitness.fires,Recursive.structureRoot EtaWitness.unitEquality,Recursive.ofProjectionStructure (Recursive.structureStep EtaWitness.unitEquality)⟩

-- Fire the installed Eq.rec at an open proof, with Eq.refl as the fabricated major.
theorem recursorKWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (args : List Expr) (ty out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧
      Recursive.Agreements source ds names env ∧
      names.constant 2 = ConLeche.eqName.str "rec" ∧
      names.constant 1 = ConLeche.eqReflName ∧ args.length = 5 ∧
      let call := (args ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [.succ .zero,.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .k call out ∧ call ≠ out ∧
      Recursive.UsesGuard source ds .opaqueHead call true ∧ Recursive.Full source ds (.stuck call true) ∧ Recursive.Full source ds (.red call out) := by
  exact ⟨_,_,_,_,KWitness.args ++ [KWitness.val],KWitness.family,_,KWitness.model V,KWitness.allAgreements,rfl,rfl,rfl,KWitness.callScope,
    Recursive.kUsage KWitness.fires,(fun h => nomatch h),⟨_,KWitness.opaqueGuardAt,fun _ h => h⟩,KWitness.opaqueGuard,
    Recursive.kFires KWitness.fires⟩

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
      Recursive.UsesIota source ds .ordinary call out ∧ call ≠ out ∧ Recursive.Full source ds (.red call out) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,IotaWitness.zeroUse,(fun h => nomatch h),IotaWitness.zeroUse.fires⟩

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
        Recursive.Full source ds (.red call pred) ∧ Recursive.Full source ds (.defeq call pred true) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,_,⟨m⟩,IotaWitness.succAll,rfl,rfl,rfl,IotaWitness.succUse,(fun h => nomatch h),
    Recursive.NatConversion.succToPred,Recursive.NatConversion.successorEquality⟩

-- The same installed table supports comparing a variable with its constructor at its projection.
theorem structureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let a : Expr := .fvar 0 (.const 10 [])
      Recursive.UsesStructure source ds .struct a (.app (.const 9 []) (.proj 10 0 a)) true ∧
      Recursive.Full source ds (.defeq a (.app (.const 9 []) (.proj 10 0 a)) true) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  exact ⟨Recursive.structureRoot StructureModel.compares,Recursive.ofProjectionStructure (Recursive.structureStep StructureModel.compares)⟩

-- A checked application consumes a projection reduction through conversion.
theorem projectionConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 t
      let x := Expr.proj 10 0 (.app (.const 9 []) a)
      let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f x)
      let fn := Expr.fvar 3 (.pi (.app f a) (.sort .zero))
      Recursive.Full s ds (.red x a) ∧ .app f x ≠ Expr.app f a ∧
      Recursive.Full s ds (.defeq (.app f x) (.app f a) true) ∧
      StoreScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Full s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  dsimp only
  let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
  let a := Expr.fvar 0 t
  let x := Expr.proj 10 0 (.app (.const 9 []) a)
  let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
  have step : Recursive.CoreTree StructureModel.source Examples.rowDeclarations.toDeclarations (.red x a) := by
    apply Recursive.derive
    apply Core.Recursive.RowWith.reduce
    apply ProjectionRows.ReductionWith.red_proj (step := Or.inl rfl)
    · apply fieldView.mpr
      refine ⟨9,0,1,2,0,[],[a],⟨rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl⟩,?_,?_,
        ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
      · exact .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
      · exact .get_last [] _ _ rfl
    · exact ⟨rfl,rfl⟩
  have cmp := Recursive.compareReduction step
    (.shape_other a a [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl⟩
  have lifted := Recursive.compareArguments (t := .pi t (.sort (.succ .zero))) 1 cmp ⟨rfl,rfl⟩
  exact ⟨Recursive.ofProjectionStructure step,(fun h => nomatch h),Recursive.ofProjectionStructure lifted,by simp [StoreScoped,Expr.lbr,Expr.fvb],Recursive.ofProjectionStructure (Recursive.checkConversion 2 lifted ⟨rfl,rfl⟩)⟩

-- One declaration stream supplies data projections, structure eta and both string reductions.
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
        ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.empty] := by
  obtain ⟨m⟩ := DataWitness.modeled V
  refine ⟨_,_,_,_,m,DataWitness.Large.allAgreements,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    by simp [StoreScoped,Expr.lbr,Expr.fvb],by simp [StoreScoped],
    by simp [StoreScoped,Expr.lbr,Expr.fvb],by simp [StoreScoped],by simp [StoreScoped],
    DataWitness.secondField,DataWitness.nestedProjection,
    DataWitness.underLambda,DataWitness.pairRoot,DataWitness.compares,DataWitness.stringFieldRoot,DataWitness.stringFieldRed,⟨_,DataWitness.stringIotaRoot⟩,DataWitness.stringComputes,
    DataWitness.Large.accComputes,DataWitness.Large.classComputes,by simp [StoreScoped,Expr.lbr,Expr.fvb],by simp [StoreScoped,Expr.lbr,Expr.fvb],
    DataWitness.Large.checkUsing rfl DataWitness.Large.accComputes,DataWitness.Large.checkUsing rfl DataWitness.Large.classComputes,
    DataWitness.distinctPairs m⟩
  intro nm hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
        StoreScoped (fun i => i < 6) use ∧ Recursive.Full s ds (.check use (.sort .zero)) := by
  refine ⟨_,_,_,_,DataWitness.modeled V,DataWitness.Large.allAgreements,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,
    (fun h => nomatch h),DataWitness.Large.Focused.regular,?_,_,_,_,DataWitness.Large.Focused.fires,
    DataWitness.Large.Focused.computes,?_,DataWitness.Large.checkUsing rfl DataWitness.Large.Focused.computes⟩
  · intro strict guard output
    obtain rfl := guard rfl
    cases output.2.2 <;> contradiction
  · change StoreScoped _ (DataWitness.Large.application DataWitness.Large.Focused.call)
    simp [DataWitness.Large.application,DataWitness.Large.Focused.call,DataWitness.Large.Focused.pre,
      DataWitness.Large.Focused.mot,DataWitness.Large.Focused.branch,DataWitness.Large.Focused.constructor,
      DataWitness.Large.Focused.field,DataWitness.Large.Focused.below,DataWitness.Large.Focused.fam,
      DataWitness.Large.Focused.relation,DataWitness.Large.Focused.lhs,DataWitness.Large.Focused.rhsIndex,
      DataWitness.Large.Focused.x,DataWitness.Large.Focused.y,DataWitness.Large.Focused.nat,
      AccExample.apps,AccExample.family,AccExample.introTerm,DataWitness.Large.prop,StoreScoped,Expr.lbr,Expr.fvb]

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
      StoreScoped (fun i => i < 7) app ∧ Recursive.Full s ds (.check app prop) := by
  exact ⟨_,_,_,_,AndWitness.modeled V,AndWitness.allAgreements,rfl,rfl,rfl,
    AndWitness.computes,AndWitness.secondProjection,⟨_,AndWitness.stuckOne,fun _ h => h⟩,Recursive.GuardConversion.stuck,Recursive.GuardConversion.converts,
    by simp [StoreScoped,Expr.lbr,Expr.fvb],Recursive.GuardConversion.checks⟩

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
        StoreScoped (fun i => i < 2) app ∧ Recursive.Full s ds (.check app nat) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,rfl,
    Recursive.NatConversion.innerToZero,Recursive.NatConversion.nested,Recursive.NatConversion.result,(fun h => nomatch h),(fun h => nomatch h),Recursive.NatConversion.reduce _ rfl (.inl rfl),
    Recursive.NatConversion.betas,Recursive.NatConversion.converts,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    Recursive.NatConversion.checks⟩

-- An application checks its argument by comparing a structure variable with its eta expansion.
theorem structureConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s ds n env ∧
      let a := Expr.fvar 0 (.const 10 [])
      let b := Expr.app (.const 9 []) (.proj 10 0 a)
      let f := Expr.fvar 1 (.pi (.const 10 []) (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f a)
      let fn := Expr.fvar 3 (.pi (.app f b) (.sort .zero))
      a ≠ b ∧ Recursive.Full s ds (.defeq a b true) ∧
      StoreScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Full s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  dsimp only
  have step := Recursive.structureStep StructureModel.compares
  exact ⟨(fun h => nomatch h),Recursive.ofProjectionStructure step,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    Recursive.ofProjectionStructure (Recursive.checkConversion 2 (Recursive.compareArguments (t := .pi (.const 10 []) (.sort (.succ .zero))) 1 step ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)⟩

-- The installed field body supports both grades of projection typing of a structure variable.
theorem projectionTypingWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      ∀ full : Bool, let f := Expr.proj 10 0 (.fvar 0 (.const 10 []))
      let t := Expr.pi Examples.propSort (.pi (.bvar 0) (.bvar 1))
      Recursive.UsesProjectionTyping source ds full 10 0 (.fvar 0 (.const 10 [])) t ∧
      Recursive.Full source ds (if full then .check f t else .infer f t) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  intro full; exact ⟨Recursive.typeRoot (StructureModel.typesProjection full),Recursive.projectTypes (StructureModel.typesProjection full)⟩

-- A modeled one-field structure projects the argument of its constructor.
theorem projectionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source ds names env ∧
      let x : Expr := .fvar 0 (.pi Examples.propSort (.pi (.bvar 0) (.bvar 1)))
      Recursive.UsesProjection source ds .field (.proj 10 0 (.app (.const 9 []) x)) x ∧
      Recursive.Full source ds (.red (.proj 10 0 (.app (.const 9 []) x)) x) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  exact ⟨Recursive.projectRoot StructureModel.projects,Recursive.projectFires StructureModel.projects⟩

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
      Recursive.UsesStructure source ds .struct a b true ∧ Recursive.Full source ds (.defeq a b true) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,
    StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  dsimp only
  exact ⟨Recursive.projectRoot StructureModel.projects,Recursive.projectFires StructureModel.projects,
    fun full => ⟨Recursive.typeRoot (StructureModel.typesProjection full),
      Recursive.projectTypes (StructureModel.typesProjection full)⟩,
    Recursive.structureRoot StructureModel.compares,
    Recursive.ofProjectionStructure (Recursive.structureStep StructureModel.compares)⟩

theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (facts : Recursive.Agreements source ds names env) (r : Reindexing) :
    Recursive.FullClaims V source ds names env m φ r := Recursive.fullClaims m facts.environment facts.projection facts.projectionBodies facts.structureEta
    facts.recursor facts.recursorDomain facts.recursorK facts.quotientLift facts.quotientInd r

theorem universeSupport (names : Names) (φ : ConLeche.Name → Nat) : UniverseSupport names φ := ⟨fun _ h => zeroEval names φ h, fun _ h => positiveEval names φ h,fun _ _ h => parameterArray h⟩

theorem soundnessAtDepth (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (facts : Recursive.Agreements source ds names env) (depth : Nat) :
    Recursive.FullClaims V source ds names env m φ
      ⟨fun i => i < depth,id,depth,fun _ h => h,fun _ _ _ _ h => h⟩ := soundness V source ds names env m φ facts _

-- The typed String former participates in full checking before String.ofList is installed.
theorem stringPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.stringAddress 0 = some .stringType ∧ s.constType 0 0 Examples.typeSort 1 ∧
      n.constant 0 = ConLeche.stringName ∧ env.find? ConLeche.stringName =
        some (.indInfo ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.stringOfListName = none ∧
      Checked.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by
  refine ⟨PrefixModel.source false,PrefixModel.names ConLeche.stringName,PrefixModel.stringTarget,_,PrefixModel.stringModel V,
    PrefixModel.agrees false rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  exact Recursive.baseFull (.check_const 0 0 1 [] _ _ rfl ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

-- The typed Nat former participates in full checking before either constructor is installed.
theorem natPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.natAddress 0 = true ∧ s.constType 0 0 Examples.typeSort 1 ∧ n.constant 0 = ConLeche.natName ∧
      env.find? ConLeche.natName = some (.indInfo ⟨ConLeche.natName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.natZeroName = none ∧ env.find? ConLeche.natSuccName = none ∧
      Checked.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by
  refine ⟨PrefixModel.source true,PrefixModel.names ConLeche.natName,PrefixModel.natTarget,_,PrefixModel.natModel V,
    PrefixModel.agrees true rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  exact Recursive.baseFull (.check_const 0 0 1 [] _ _ rfl ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      Checked.Red source RecursorRows.emptyDeclarations (.const 0 []) (.sort .zero) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Checked.Infer source RecursorRows.emptyDeclarations (.const 0 []) (.sort (.succ .zero)) ∧
      Checked.DefEq source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Checked.Check source RecursorRows.emptyDeclarations (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      StoreScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) := by
  obtain ⟨s,n,e,m,ag,r,c,i,q,v,sc⟩ := witnessDerivations V
  exact ⟨s,
    n,
    e,
    m,
    ag,
    Recursive.fullLegacy (f := .red _ _) r,
    Recursive.fullLegacy (f := .check _ _) c,
    Recursive.fullLegacy (f := .infer _ _) i,
    Recursive.fullLegacy (f := .defeq _ _ _) q,
    Recursive.fullLegacy (f := .check _ _) v,
    sc⟩

theorem primitiveOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements Examples.primitiveEnv RecursorRows.emptyDeclarations names env ∧ Recursive.Agreements Examples.fallbackEnv RecursorRows.emptyDeclarations names env ∧
      Checked.Red Examples.fallbackEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Checked.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by
  obtain ⟨n,e,m,ag,ag2,r,ops,ne,a,b,c⟩ := PrimitiveWitness.installed V
  exact ⟨n,
    e,
    m,
    emptyAgreement ag (fun _ _ _ _ h => h.elim) (fun _ => rfl),
    emptyAgreement ag2 (fun _ _ _ _ h => h.elim) (fun _ => rfl),
    Recursive.fullLegacy (f := .red _ _) r,
    ops,
    ne,
    Recursive.fullLegacy (f := .red _ _) a,
    Recursive.fullLegacy (f := .red _ _) b,
    Recursive.fullLegacy (f := .red _ _) c⟩

theorem divisionOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
      (slot provider : Nat) (ty : Expr),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Checked.Red source RecursorRows.emptyDeclarations (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
      ConLeche.SetTheory.app (ConLeche.SetTheory.app (m.M (names.constant slot) [])
        (ConLeche.SetTheory.vnat 7)) (ConLeche.SetTheory.vnat 2) = ConLeche.SetTheory.vnat 3 := by
  obtain ⟨s,n,e,m,k,p,t,ag,cl,ct,name,found,r,v⟩ := DivisionWitness.installed V
  exact ⟨s,
    n,
    e,
    m,
    k,
    p,
    t,
    ag,
    cl,
    ct,
    name,
    found,
    Recursive.fullLegacy (f := .red _ _) r,
    v⟩

theorem naturalLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.natLit 16777216) (.const 0 []) ∧ Checked.Infer source RecursorRows.emptyDeclarations (.natLit 0) (.const 0 []) ∧
      Checked.Red source RecursorRows.emptyDeclarations (.natLit 0) (.const 1 []) ∧ Checked.Red source RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by
  obtain ⟨s,n,e,m,ag,ops,c,i,r,z⟩ := LiteralWitness.modelWithLiterals V
  exact ⟨s,
    n,
    e,
    m,
    ag,
    ops,
    Recursive.fullLegacy (f := .check _ _) c,
    Recursive.fullLegacy (f := .infer _ _) i,
    Recursive.fullLegacy (f := .red _ _) r,
    Recursive.fullLegacy (f := .red _ _) z⟩

theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Checked.Check source RecursorRows.emptyDeclarations (.strLit "λ") (.const 0 []) ∧
      ∃ arg, Checked.DefEq source RecursorRows.emptyDeclarations (.strLit "λ") (.app (.const 1 []) arg) true := by
  obtain ⟨s,n,e,m,ag,ops,c,x,q⟩ := StringWitness.stringPackage V
  exact ⟨s,
    n,
    e,
    m,
    ag,
    ops,
    Recursive.fullLegacy (f := .check _ _) c,
    x,
    Recursive.fullLegacy (f := .defeq _ _ _) q⟩

theorem noModelUniversalConstant (V : Type _) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (name : ConLeche.Name) (ci : ConLeche.ConstantInfo) (found : env.find? name = some ci)
    (type : ci.toConstantVal.type = .forallE (.sort .zero) (.bvar 0)) :
    ¬Nonempty (ConLeche.Model.EnvModel V env) := by
  rintro ⟨m⟩
  let vals := ci.toConstantVal.levelParams.map (fun _ => 0)
  have h := (m.const_ty name ci found vals (by simp [vals])).2
  rw [type] at h
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at h
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV h (empty_mem_univ 0))

theorem noUniversalProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (e : Expr)
    (noFree : e.fvb = 0) : ¬Core.Recursive.Check (Recursive.Base source) e (.pi (.sort .zero) (.bvar 0)) := by
  simp only [Core.Recursive.Red,Core.Recursive.Check,Core.Recursive.Infer,Core.Recursive.DefEq,Recursive.Base,Recursive.strengthenedBase_iff,Recursive.legacy,if_true] at *
  intro derivation
  have closed : e.lbr = 0 := by
    cases derivation <;> first | exact (by assumption : closedPair _ _).1 | rfl
  let φ : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFree
  have sem := (checkSem (φ := φ) m facts derivation ⟨(· < 0),id,0,fun _ h => h,fun _ _ _ _ h => h⟩ sc).1
  obtain ⟨frame, leaves⟩ := closedFrame names id 0 e noFree closed
  have placed : ConLeche.Sem.FvarsOk m.M φ ConLeche.σ₀ tr := by
    intro l hl
    have := leaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at this
  have mem := ((sem frame).2.2 ConLeche.σ₀ placed).2.2
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at mem
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV mem (empty_mem_univ 0))


-- No closed term proves every proposition, even with all recursive rows available.
theorem noUniversalRecursiveProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (facts : EnvironmentAgreement source names env) (pa : ProjectionAgreement ds.toDeclarations names env)
    (ba : ProjectionBodiesAgree ds.toDeclarations names env) (st : StructureAgreement ds.toDeclarations names env)
    (ra : RecursorAgreement source ds names env) (da : Recursive.RecursorDomainAgreement source ds names env)
    (ka : RecursorKAgreement source ds names env) (ql : QuotientLiftAgreement source names)
    (qi : QuotientIndAgreement source names) (e : Expr) (noFree : e.fvb = 0) :
    ¬ Recursive.Full source ds (.check e (.pi (.sort .zero) (.bvar 0))) := by
  intro derivation
  have closed : e.lbr = 0 := by
    cases derivation with
    | step _ row _ =>
      cases row with
      | core row =>
        cases row with
        | check_proj _ _ _ _ _ cl => exact cl.1
        | base step => cases step <;> first | exact (by assumption : closedPair _ _).1 | rfl
  let φ : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFree
  let r : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
  have sem := (soundness V source ds names env m φ ⟨facts,pa,ba,st,ra,da,ka,ql,qi⟩ r).2.2.1 _ _ derivation sc
  obtain ⟨frame, leaves⟩ := closedFrame names id 0 e noFree closed
  have placed : ConLeche.Sem.FvarsOk m.M φ ConLeche.σ₀ tr := by
    intro l hl
    have := leaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at this
  have mem := ((sem frame).2.2 ConLeche.σ₀ placed).2.2
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at mem
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV mem (empty_mem_univ 0))

-- Any sub-batch containing the kept slots can replay the base derivation at its
-- original providers. Reduction and typing also certify the constants of their output.
theorem baseLocality (s : Environment) (keep available : Nat → Prop)
    (closed : Locality.ClosedBase s keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Core.Recursive.Base s f → Locality.Output keep f ∧ Core.Recursive.Base (Locality.source s available) f) ∧
    (Recursive.Base s f → Locality.Output keep f ∧ Recursive.Base (Locality.source s available) f) := by
  exact ⟨fun h => Locality.replayBaseTree s keep available false closed included h subjects,
    fun h => Locality.replayBaseTree s keep available true closed included h subjects⟩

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
  exact Locality.twoAxioms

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
  exact Locality.literalRead

-- The ordinary and strengthened circuit trees both replay. The available slots
-- may strictly contain keep. Only keep itself must be closed under dependencies.
theorem coreLocality (s : Environment) (ds : RecursorRows.Declarations) (keep available : Nat → Prop)
    (closed : Locality.Closed s ds keep) (included : ∀ i, keep i → available i)
    (f : Core.Recursive.Fact) (subjects : Locality.Subjects keep f) :
    (Core.Recursive.Full s ds f → Locality.Output keep f ∧
      Core.Recursive.Full (Locality.source s available) (Locality.tables ds available) f) ∧
    (Recursive.Full s ds f → Locality.Output keep f ∧
      Recursive.Full (Locality.source s available) (Locality.tables ds available) f) := by
  exact ⟨fun h => Locality.replayFull false closed included h subjects,
    fun h => Locality.replayFull true closed included h subjects⟩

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
  exact ⟨fun h => Locality.replayPins false closed included h subjects,
    fun h => Locality.replayPins true closed included h subjects⟩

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
  exact Locality.unusedPin

-- Empty-set eligibility suffices for the pin clause of the masked source.
theorem implicitPinsKept (s : Environment) (eligible : Nat → Bool) (keep : Nat → Prop)
    (included : ∀ c, eligible c = true → keep c) (c n : Nat)
    (pin : Locality.ImplicitPin (Locality.pinSource s eligible) c n) : keep c := by
  exact included c (Locality.pinTest.mp pin).1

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
  exact Locality.twoBlocks

end VLean.CoreSoundness
