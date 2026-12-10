import Proof.CoreSoundness.SharedWitness
import Proof.CoreSoundness.ErasedRows
import Proof.CoreLocality.Theorems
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

The core statements below still take agreement hypotheses for arbitrary
contexts. The admission proofs establish arithmetic agreement for the
structural operations and shift-left in Covered histories, and for the
other seven operations in ArithmeticCovered histories under checker
acceptance. The string certificate challenge likewise supplies string
typing, expansion and equality agreement under acceptance of the
extended prelude. No reserved rule for autoParam is added.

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

When written (against PR #62), the implicit pin checks required the empty set at the following
ConstType reads, using the slot already selected by the address lookup.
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
five iota rules and two quotient reductions. The independent level comparison
covers the eight geq cases.

PointStep represents adm-{axiom,def,thm,opaque}. QuotientStep represents
adm-quot-{type,mk,lift,ind}. The 37 names reached only through the family witness
include five open-tele and annotation cases and 17 cases of IndMember, Occurs,
LocalsAfter, ClosePi, CloseLam and LamTail. The other 15 plain-family term cases
correspond to adm-empty, adm-direct, adm-direct-prop, adm-family-type, adm-family,
family-ctor, ctor-parent, ctor-field, the three family-fields cases,
family-hyps-{nil,plain} and recursor-{rule,direct-rule}. This count treats the
combined term checks and publications as coverage only within FamilyStep's scope.

The 70 remaining names have no Lean rule. They are the 54 nested-* names,
adm-nested-block, block-type, template-absent-{nil,step}, adm-family-block,
family-hyps-{rec,erased}, inductive-interfaces, admission-span, contains-{nil,snoc},
scope-clear, and digest, ldigest, bldigest and ladigest.

-/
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
import Proof.CoreSoundness.LevelEvaluation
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
import Proof.CoreSoundness.RuleObservations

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
    (h : StructureRows.EtaExpansion ds eq infer red a b) :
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
    (h : QuotientRows.Induction source (Core.Recursive.Red (Recursive.Base source)) (Core.Recursive.DefEq (Recursive.Base source)) e out) :
    ConLeche.Model.Rules.RedSem m.M φ depth (term names index e) (term names index out) := by
  simp only [Recursive.baseRed,Recursive.baseDefEq] at h
  exact QuotientProof.indSound m φ facts pin index depth (QuotientRows.eraseInd h)

theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements Examples.quotEnv RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Induction Examples.quotEnv (Core.Recursive.Red (Recursive.Base Examples.quotEnv)) (Core.Recursive.DefEq (Recursive.Base Examples.quotEnv))
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) ∧
      (∀ ds : RecursorRows.Declarations, Recursive.Full Examples.quotEnv ds
        (.red Examples.quotIndCall (.app Examples.identity Examples.typeSort))) := by
  obtain ⟨names,env,m,ag,ql,ind,ops,h⟩ := QuotientWitness.witness V
  exact ⟨names,env,m,noFamilyRows ag (fun _ _ _ _ h => h.elim) ql ind,ops,by simpa only [Recursive.baseRed,Recursive.baseDefEq] using QuotientRows.toInduction h,fun _ => Recursive.quotientIndFires h⟩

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

theorem quotientConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (ds : RecursorRows.Declarations),
      let s := Examples.Lift.source
      let n := Examples.Lift.names
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
      let call := Examples.Lift.typedCall
      let p := Examples.Lift.carrier
      let app := Expr.app (.fvar 4 (.pi p (.sort .zero))) (.fvar 3 call)
      Recursive.Full s ds (.red call (.app Examples.Lift.fn Examples.Lift.proofArg)) ∧
      Recursive.Full s ds (.defeq call p true) ∧ TermScoped (fun i => i < 5) app ∧
      Recursive.Full s ds (.check app (.sort .zero)) := by
  obtain ⟨env,m,ag,ql,_,_⟩ := QuotientLift.checkedWitness V
  exact ⟨env,Recursive.QuotientConversion.ds,⟨m⟩,⟨ag,Recursive.QuotientConversion.projectionFacts,
    Recursive.QuotientConversion.bodyFacts,Recursive.QuotientConversion.structureFacts,
    Recursive.QuotientConversion.recFacts,Recursive.QuotientConversion.domainFacts,
    Recursive.QuotientConversion.kFacts,ql,Recursive.QuotientConversion.indFacts⟩,Recursive.QuotientConversion.fire,
    Recursive.QuotientConversion.equality,by
      simp [Examples.Lift.typedCall,Examples.Lift.respects,Examples.Lift.carrier,Examples.Lift.fn,Examples.Lift.relation,
        Examples.Lift.proofArg,Examples.propSort,TermScoped,Expr.lbr,Expr.fvb],Recursive.QuotientConversion.checks⟩

theorem quotientLiftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements Examples.Lift.source RecursorRows.emptyDeclarations Examples.Lift.names env ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.checkedCall
        (.app Examples.Lift.fn Examples.Lift.proofArg) ∧
      Recursive.LiftStep Examples.Lift.source (Recursive.Base Examples.Lift.source) Examples.Lift.positiveCall Examples.Lift.reduct := by
  obtain ⟨env,m,ag,ql,a,b⟩ := QuotientLift.checkedWitness V
  exact ⟨env,m,noFamilyRows ag (fun _ _ _ _ h => h.elim) ql Recursive.QuotientConversion.indFacts,Recursive.liftBase a,Recursive.liftBase b⟩

theorem quotientLiftCounterexample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.Lift.source Examples.Lift.names env ∧
      TermScoped (fun i => i < 2) Examples.Lift.call ∧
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
    (valid : TermScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) :=
  frameOfValidStore names r e valid closed

theorem recursorGuardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      CoreSoundness.Agreements source ds names env ∧
      names.constant 0 = ConLeche.natName ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      let nat := Expr.const 0 []
      let call := [Expr.lam nat nat, .const 1 [], Expr.lam nat (.lam nat (.bvar 0)), .fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesGuard source ds .many call true ∧ Recursive.Full source ds (.stuck call true) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,IotaWitness.manyUse,IotaWitness.manyUse.fires⟩

theorem recursorEtaWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      let u := Expr.const 0 []
      let call := [Expr.lam u u,.const 1 [],.fvar 0 u].foldl Expr.app (.const 2 [.succ .zero])
      TermScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .eta call out ∧ call ≠ out ∧
      Recursive.Full source ds (.red call out) ∧ Recursive.UsesStructure source ds .unit (.fvar 0 u) (.fvar 1 u) true ∧
      Recursive.Full source ds (.defeq (.fvar 0 u) (.fvar 1 u) true) := by
  exact ⟨_,_,_,_,_,EtaWitness.modeled V,EtaWitness.allAgreements,EtaWitness.callScope,Recursive.etaUsage EtaWitness.fires,
    (fun h => nomatch h),Recursive.etaFires EtaWitness.fires,Recursive.structureRoot EtaWitness.unitEquality,Recursive.ofProjectionStructure (Recursive.structureStep EtaWitness.unitEquality)⟩

theorem recursorKWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (args : List Expr) (ty out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧
      CoreSoundness.Agreements source ds names env ∧
      names.constant 2 = ConLeche.eqName.str "rec" ∧
      names.constant 1 = ConLeche.eqReflName ∧ args.length = 5 ∧
      let call := (args ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [.succ .zero,.succ .zero])
      TermScoped (fun i => i < 1) call ∧ Recursive.UsesIota source ds .k call out ∧ call ≠ out ∧
      Recursive.UsesGuard source ds .opaqueHead call true ∧ Recursive.Full source ds (.stuck call true) ∧ Recursive.Full source ds (.red call out) := by
  exact ⟨_,_,_,_,KWitness.args ++ [KWitness.val],KWitness.family,_,KWitness.model V,KWitness.allAgreements,rfl,rfl,rfl,KWitness.callScope,
    Recursive.kUsage KWitness.fires,(fun h => nomatch h),⟨_,KWitness.opaqueGuardAt,fun _ h => h⟩,KWitness.opaqueGuard,
    Recursive.kFires KWitness.fires⟩

theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 1 = ConLeche.natZeroName ∧
      let nat := Expr.const 0 []
      let zero := Expr.const 1 []
      let call := [Expr.lam nat nat, zero, Expr.lam nat (.lam nat (.bvar 0)), zero].foldl
        Expr.app (.const 3 [.succ .zero])
      Recursive.UsesIota source ds .ordinary call out ∧ call ≠ out ∧ Recursive.Full source ds (.red call out) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,IotaWitness.zeroUse,(fun h => nomatch h),IotaWitness.zeroUse.fires⟩

theorem recursorSuccessorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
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

theorem structureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      let a : Expr := .fvar 0 (.const 10 [])
      Recursive.UsesStructure source ds .struct a (.app (.const 9 []) (.proj 10 0 a)) true ∧
      Recursive.Full source ds (.defeq a (.app (.const 9 []) (.proj 10 0 a)) true) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  exact ⟨Recursive.structureRoot StructureModel.compares,Recursive.ofProjectionStructure (Recursive.structureStep StructureModel.compares)⟩

theorem projectionConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
      let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 t
      let x := Expr.proj 10 0 (.app (.const 9 []) a)
      let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f x)
      let fn := Expr.fvar 3 (.pi (.app f a) (.sort .zero))
      Recursive.Full s ds (.red x a) ∧ .app f x ≠ Expr.app f a ∧
      Recursive.Full s ds (.defeq (.app f x) (.app f a) true) ∧
      TermScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Full s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  dsimp only
  let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
  let a := Expr.fvar 0 t
  let x := Expr.proj 10 0 (.app (.const 9 []) a)
  let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
  have step : Recursive.CoreTree StructureModel.source Examples.rowDeclarations.toDeclarations (.red x a) := by
    apply Recursive.derive
    apply Core.Recursive.CoreRow.reduce
    apply ProjectionRows.Reduction.red_proj (step := Or.inl rfl)
    · apply fieldView.mpr
      refine ⟨9,0,1,2,0,[],[a],⟨rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl⟩,?_,?_,
        ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
      · exact .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
      · exact .get_last [] _ _ rfl
    · exact ⟨rfl,rfl⟩
  have cmp := Recursive.compareReduction step
    (.shape_other a a [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl⟩
  have lifted := Recursive.compareArguments (t := .pi t (.sort (.succ .zero))) 1 cmp ⟨rfl,rfl⟩
  exact ⟨Recursive.ofProjectionStructure step,(fun h => nomatch h),Recursive.ofProjectionStructure lifted,by simp [TermScoped,Expr.lbr,Expr.fvb],Recursive.ofProjectionStructure (Recursive.checkConversion 2 lifted ⟨rfl,rfl⟩)⟩

theorem dataStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env)
      (m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements s ds n env ∧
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
      TermScoped (fun i => i < 2) x ∧ TermScoped (fun i => i < 2) y ∧
      TermScoped (fun i => i < 2) (.lam pp (.proj 9 1 (.bvar 0))) ∧
      TermScoped (fun i => i < 2) ctor ∧ TermScoped (fun _ => False) (.proj 0 0 (.strLit "λ")) ∧
      TermScoped (fun _ => False) stringCall ∧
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
      TermScoped (fun i => i < 6) (consume accCall) ∧ TermScoped (fun i => i < 6) (consume clsCall) ∧
      Recursive.Full s ds (.check (consume accCall) prop) ∧ Recursive.Full s ds (.check (consume clsCall) prop) ∧
      let U := (ConLeche.SetTheory.univ 0 : V)
      ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.unitSet] ≠
        ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.empty] := by
  obtain ⟨m⟩ := DataWitness.modeled V
  refine ⟨_,_,_,_,m,DataWitness.Large.allAgreements,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [TermScoped,Expr.lbr,Expr.fvb],
    by simp [TermScoped,Expr.lbr,Expr.fvb],by simp [TermScoped],
    by simp [TermScoped,Expr.lbr,Expr.fvb],by simp [TermScoped],by simp [TermScoped],
    DataWitness.secondField,DataWitness.nestedProjection,
    DataWitness.underLambda,DataWitness.pairRoot,DataWitness.compares,DataWitness.stringFieldRoot,DataWitness.stringFieldRed,⟨_,DataWitness.stringIotaRoot⟩,DataWitness.stringComputes,
    DataWitness.Large.accComputes,DataWitness.Large.classComputes,by simp [TermScoped,Expr.lbr,Expr.fvb],by simp [TermScoped,Expr.lbr,Expr.fvb],
    DataWitness.Large.checkUsing rfl DataWitness.Large.accComputes,DataWitness.Large.checkUsing rfl DataWitness.Large.classComputes,
    DataWitness.distinctPairs m⟩
  intro nm hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem regularIndexWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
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
        TermScoped (fun i => i < 6) use ∧ Recursive.Full s ds (.check use (.sort .zero)) := by
  refine ⟨_,_,_,_,DataWitness.modeled V,DataWitness.Large.allAgreements,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,
    (fun h => nomatch h),DataWitness.Large.Focused.regular,?_,_,_,_,DataWitness.Large.Focused.fires,
    DataWitness.Large.Focused.computes,?_,DataWitness.Large.checkUsing rfl DataWitness.Large.Focused.computes⟩
  · intro strict guard output
    obtain rfl := guard rfl
    cases output.2.2 <;> contradiction
  · change TermScoped _ (DataWitness.Large.application DataWitness.Large.Focused.call)
    simp [DataWitness.Large.application,DataWitness.Large.Focused.call,DataWitness.Large.Focused.pre,
      DataWitness.Large.Focused.mot,DataWitness.Large.Focused.branch,DataWitness.Large.Focused.constructor,
      DataWitness.Large.Focused.field,DataWitness.Large.Focused.below,DataWitness.Large.Focused.fam,
      DataWitness.Large.Focused.relation,DataWitness.Large.Focused.lhs,DataWitness.Large.Focused.rhsIndex,
      DataWitness.Large.Focused.x,DataWitness.Large.Focused.y,DataWitness.Large.Focused.nat,
      AccExample.apps,AccExample.family,AccExample.introTerm,DataWitness.Large.prop,TermScoped,Expr.lbr,Expr.fvb]

theorem andEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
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
      TermScoped (fun i => i < 7) app ∧ Recursive.Full s ds (.check app prop) := by
  exact ⟨_,_,_,_,AndWitness.modeled V,AndWitness.allAgreements,rfl,rfl,rfl,
    AndWitness.computes,AndWitness.secondProjection,⟨_,AndWitness.stuckOne,fun _ h => h⟩,Recursive.GuardConversion.stuck,Recursive.GuardConversion.converts,
    by simp [TermScoped,Expr.lbr,Expr.fvb],Recursive.GuardConversion.checks⟩

theorem recursorConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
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
        TermScoped (fun i => i < 2) app ∧ Recursive.Full s ds (.check app nat) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,⟨m⟩,IotaWitness.allAgreements,rfl,rfl,rfl,
    Recursive.NatConversion.innerToZero,Recursive.NatConversion.nested,Recursive.NatConversion.result,(fun h => nomatch h),(fun h => nomatch h),Recursive.NatConversion.reduce _ rfl (.inl rfl),
    Recursive.NatConversion.betas,Recursive.NatConversion.converts,by simp [TermScoped,Expr.lbr,Expr.fvb],
    Recursive.NatConversion.checks⟩

theorem structureConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s ds n env ∧
      let a := Expr.fvar 0 (.const 10 [])
      let b := Expr.app (.const 9 []) (.proj 10 0 a)
      let f := Expr.fvar 1 (.pi (.const 10 []) (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f a)
      let fn := Expr.fvar 3 (.pi (.app f b) (.sort .zero))
      a ≠ b ∧ Recursive.Full s ds (.defeq a b true) ∧
      TermScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Full s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  dsimp only
  have step := Recursive.structureStep StructureModel.compares
  exact ⟨(fun h => nomatch h),Recursive.ofProjectionStructure step,by simp [TermScoped,Expr.lbr,Expr.fvb],
    Recursive.ofProjectionStructure (Recursive.checkConversion 2 (Recursive.compareArguments (t := .pi (.const 10 []) (.sort (.succ .zero))) 1 step ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)⟩

theorem projectionTypingWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      ∀ full : Bool, let f := Expr.proj 10 0 (.fvar 0 (.const 10 []))
      let t := Expr.pi Examples.propSort (.pi (.bvar 0) (.bvar 1))
      Recursive.UsesProjectionTyping source ds full 10 0 (.fvar 0 (.const 10 [])) t ∧
      Recursive.Full source ds (if full then .check f t else .infer f t) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  intro full; exact ⟨Recursive.typeRoot (StructureModel.typesProjection full),Recursive.projectTypes (StructureModel.typesProjection full)⟩

theorem projectionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      let x : Expr := .fvar 0 (.pi Examples.propSort (.pi (.bvar 0) (.bvar 1)))
      Recursive.UsesProjection source ds .field (.proj 10 0 (.app (.const 9 []) x)) x ∧
      Recursive.Full source ds (.red (.proj 10 0 (.app (.const 9 []) x)) x) := by
  refine ⟨StructureModel.source,StructureModel.tables,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.allAgreements,?_⟩
  exact ⟨Recursive.projectRoot StructureModel.projects,Recursive.projectFires StructureModel.projects⟩

theorem projectionStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source ds names env ∧
      let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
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
    (declarations : RecursorRows.Declarations) (names : Names) (target : ConLeche.Env) (model : ConLeche.Model.EnvModel V target)
    (levels : ConLeche.Name → Nat) (agreements : CoreSoundness.Agreements source declarations names target) (reindexing : Reindexing) :
    CoreSoundness.FullClaims V source declarations names target model levels reindexing := Recursive.fullClaims model agreements.environment agreements.projection agreements.projectionBodies agreements.structureEta
    agreements.recursor agreements.recursorDomain agreements.recursorK agreements.quotientLift agreements.quotientInd reindexing


theorem soundnessAtDepth (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
    (φ : ConLeche.Name → Nat) (facts : CoreSoundness.Agreements source ds names env) (depth : Nat) :
    CoreSoundness.FullClaims V source ds names env m φ
      ⟨fun i => i < depth,id,depth,fun _ h => h,fun _ _ _ _ h => h⟩ := soundness V source ds names env m φ facts _

theorem stringPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.stringAddress 0 = some .stringType ∧ s.constType 0 0 Examples.typeSort 1 ∧
      n.constant 0 = ConLeche.stringName ∧ env.find? ConLeche.stringName =
        some (.indInfo ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.stringOfListName = none ∧
      Core.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by
  refine ⟨PrefixModel.source false,PrefixModel.names ConLeche.stringName,PrefixModel.stringTarget,_,PrefixModel.stringModel V,
    PrefixModel.agrees false rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  exact Recursive.baseFull (.check_const 0 0 1 [] _ _ rfl ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem natPrefixWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (n : Names) (env : ConLeche.Env) (caps : ConLeche.IndCaps),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements s RecursorRows.emptyDeclarations n env ∧
      s.natAddress 0 = true ∧ s.constType 0 0 Examples.typeSort 1 ∧ n.constant 0 = ConLeche.natName ∧
      env.find? ConLeche.natName = some (.indInfo ⟨ConLeche.natName,[],.sort (.succ .zero)⟩ caps) ∧
      env.find? ConLeche.natZeroName = none ∧ env.find? ConLeche.natSuccName = none ∧
      Core.Check s RecursorRows.emptyDeclarations (.const 0 []) Examples.typeSort := by
  refine ⟨PrefixModel.source true,PrefixModel.names ConLeche.natName,PrefixModel.natTarget,_,PrefixModel.natModel V,
    PrefixModel.agrees true rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  exact Recursive.baseFull (.check_const 0 0 1 [] _ _ rfl ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      Core.Red source RecursorRows.emptyDeclarations (.const 0 []) (.sort .zero) ∧
      Core.Check source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Recursive.Full source RecursorRows.emptyDeclarations (.infer (.const 0 []) (.sort (.succ .zero))) ∧
      Core.DefEq source RecursorRows.emptyDeclarations (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Core.Check source RecursorRows.emptyDeclarations (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      ConLeche.Sem.Frame 1 (term names id (.fvar 0 (.sort .zero))) := by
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
    storeFrame n ⟨(· < 1), id, 1, (fun _ h => h), (fun _ _ _ _ h => h)⟩ _ sc rfl⟩

-- This witness models Nat.beq and the Bool declarations as axioms. The
-- helper for Nat.add unfolds to a modeled addition operation.
theorem primitiveOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements Examples.primitiveEnv RecursorRows.emptyDeclarations names env ∧ CoreSoundness.Agreements Examples.fallbackEnv RecursorRows.emptyDeclarations names env ∧
      Core.Red Examples.fallbackEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Core.Red Examples.primitiveEnv RecursorRows.emptyDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by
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
      CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Core.Red source RecursorRows.emptyDeclarations (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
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
      CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Core.Check source RecursorRows.emptyDeclarations (.natLit 16777216) (.const 0 []) ∧ Core.Infer source RecursorRows.emptyDeclarations (.natLit 0) (.const 0 []) ∧
      Core.Red source RecursorRows.emptyDeclarations (.natLit 0) (.const 1 []) ∧ Core.Red source RecursorRows.emptyDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by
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

-- The witness extends the Nat basis with trivial values for the string axioms.
-- All strings denote the same value in this particular model.
theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Core.Check source RecursorRows.emptyDeclarations (.strLit "λ") (.const 0 []) ∧
      ∃ arg, Core.DefEq source RecursorRows.emptyDeclarations (.strLit "λ") (.app (.const 1 []) arg) true := by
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


theorem noUniversalRecursiveProof (V : Type _) [ConLeche.SetTheory V] (source : Environment)
    (declarations : RecursorRows.Declarations) (names : Names) (target : ConLeche.Env) (model : ConLeche.Model.EnvModel V target)
    (agreements : CoreSoundness.Agreements source declarations names target) (e : Expr) (noFreeVars : e.fvb = 0) :
    ¬ Recursive.Full source declarations (.check e (.pi (.sort .zero) (.bvar 0))) := by
  intro derivation
  have closed : e.lbr = 0 := by
    cases derivation with
    | step _ row _ =>
      cases row with
      | core row =>
        cases row with
        | check_proj _ _ _ _ _ cl => exact cl.1
        | base step => cases step <;> first | exact (by assumption : closedPair _ _).1 | rfl
  let levels : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFreeVars
  let r : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
  have sem := (soundness V source declarations names target model levels agreements r).2.2.1 _ _ derivation sc
  obtain ⟨frame, leaves⟩ := closedFrame names id 0 e noFreeVars closed
  have placed : ConLeche.Sem.FvarsOk model.M levels ConLeche.σ₀ tr := by
    intro l hl
    have := leaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at this
  have mem := ((sem frame).2.2 ConLeche.σ₀ placed).2.2
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at mem
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV mem (empty_mem_univ 0))

theorem specialRulesWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesGuard s ds .opaqueHead e true ∧ Recursive.UsesIota s ds .k e out) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesIota s ds .eta e out) ∧
      (∃ s ds names e out c v args, CoreSoundness.Agreements s ds names env ∧
        Spine e (.const c [.zero,v]) args ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads => Recursive.LiftStep s reads e out)) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads =>
          QuotientRows.Induction s (Recursive.Red reads) (Recursive.DefEq reads) e out)) ∧
      (∃ s ds names nat str, CoreSoundness.Agreements s ds names env ∧
        Core.Check s ds (.natLit 0) (.const nat []) ∧ Core.Check s ds (.strLit "") (.const str [])) := SharedWitness.witness V

end VLean.CoreSoundness
