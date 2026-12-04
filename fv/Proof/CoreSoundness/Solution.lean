import Proof.CoreSoundness.FamilyEmbedding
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
import Proof.CoreSoundness.Restriction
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
    (h : StructureRows.EtaFields (DefEq source) c a exactFields fields)
    (subject : Scoped r.available a) (fieldScope : ∀ f ∈ fields, Scoped r.available f) :
    ConLeche.Model.Rules.DefEqListSem m.M φ r.depth (fields.map (term names r.index))
      (ConLeche.etaProjs (names.constant c) (term names r.index a) fields.length) :=
  StructureProof.fieldValues m φ facts r h subject fieldScope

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
    (h : QuotientRows.Reduction source (Red source) (DefEq source) .ind e out) :
    ConLeche.Model.Rules.RedSem m.M φ depth (term names index e) (term names index out) :=
  QuotientProof.indSound m φ facts pin index depth h

theorem quotientIndWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.quotEnv names env ∧ QuotientIndAgreement Examples.quotEnv names ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      QuotientRows.Reduction Examples.quotEnv (Red Examples.quotEnv) (DefEq Examples.quotEnv) .ind
        Examples.quotIndCall (.app Examples.identity Examples.typeSort) ∧
      (∀ ds : RecursorRows.Declarations, Recursive.Full Examples.quotEnv ds
        (.red Examples.quotIndCall (.app Examples.identity Examples.typeSort))) :=
  by
    obtain ⟨n,env,m,ag,ind,ops,h⟩ := QuotientWitness.witness V
    exact ⟨n,env,m,ag,ind,ops,h,fun _ => Recursive.quotientIndFires h⟩

theorem restriction (env : Environment) :
    (∀ ds f, Recursive.Full env ds f → Core.Recursive.Full env ds f) ∧
    (∀ ds f, Recursive.Provable env ds f → Core.Recursive.Provable env ds f) ∧
    (∀ a b, Red env a b → Core.Red env a b) ∧
    (∀ a b mode, DefEq env a b mode → Core.DefEq env a b mode) ∧
    (∀ a t, Check env a t → Core.Check env a t) ∧
    (∀ a t, Infer env a t → Core.Infer env a t) :=
  ⟨fun _ _ => Recursive.fullRestriction,fun _ _ => Recursive.restriction,eraseCertificates env⟩

theorem scopePreservation (env : Environment) (available : Nat → Prop) :
    (∀ e t, Red env e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Check env e t → Scoped available e → Scoped available t) ∧
    (∀ e t, Infer env e t → Scoped available e → Scoped available t) := by
  exact ⟨fun _ _ h => redScope h, fun _ _ h => checkScope h available, fun _ _ h => inferScope h available⟩

theorem reindexDerivations (env : Environment) (r : Reindexing) :
    (∀ a b, Red env a b → Red env (reindex r.index a) (reindex r.index b)) ∧
    (∀ a b mode, DefEq env a b mode → Scoped r.available a → Scoped r.available b →
      DefEq env (reindex r.index a) (reindex r.index b) mode) ∧
    (∀ a t, Check env a t → Scoped r.available a → Check env (reindex r.index a) (reindex r.index t)) ∧
    (∀ a t, Infer env a t → Scoped r.available a → Infer env (reindex r.index a) (reindex r.index t)) := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ => Renaming.red r.index, fun _ _ _ h => Renaming.mapEq h w,
    fun _ _ h => Renaming.mapCheck h w, fun _ _ h => Renaming.mapInfer h w⟩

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
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement s n env ∧
      ProjectionAgreement ds.toDeclarations n env ∧ ProjectionBodiesAgree ds.toDeclarations n env ∧
      StructureAgreement ds.toDeclarations n env ∧ RecursorAgreement s ds n env ∧
      Recursive.RecursorDomainAgreement s ds n env ∧ RecursorKAgreement s ds n env ∧
      QuotientLiftAgreement s n ∧ QuotientIndAgreement s n ∧
      let call := Examples.Lift.typedCall
      let p := Examples.Lift.carrier
      let app := Expr.app (.fvar 4 (.pi p (.sort .zero))) (.fvar 3 call)
      Recursive.Full s ds (.red call (.app Examples.Lift.fn Examples.Lift.proofArg)) ∧
      Recursive.Full s ds (.defeq call p true) ∧ StoreScoped (fun i => i < 5) app ∧
      Recursive.Full s ds (.check app (.sort .zero)) := by
  obtain ⟨env,m,ag,ql,_,_⟩ := QuotientLift.checkedWitness V
  exact ⟨env,Recursive.QuotientConversion.ds,⟨m⟩,ag,Recursive.QuotientConversion.projectionFacts,
    Recursive.QuotientConversion.bodyFacts,Recursive.QuotientConversion.structureFacts,
    Recursive.QuotientConversion.recFacts,Recursive.QuotientConversion.domainFacts,
    Recursive.QuotientConversion.kFacts,ql,Recursive.QuotientConversion.indFacts,Recursive.QuotientConversion.fire,
    Recursive.QuotientConversion.equality,by
      simp [Examples.Lift.typedCall,Examples.Lift.respects,Examples.Lift.carrier,Examples.Lift.fn,Examples.Lift.relation,
        Examples.Lift.proofArg,Examples.propSort,StoreScoped,Expr.lbr,Expr.fvb],Recursive.QuotientConversion.checks⟩

-- One model supports the representative check at zero and the positivity branch at successor zero.
theorem quotientLiftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.Lift.source Examples.Lift.names env ∧
      QuotientLiftAgreement Examples.Lift.source Examples.Lift.names ∧
      LiftReduction Examples.Lift.source Examples.Lift.checkedCall
        (.app Examples.Lift.fn Examples.Lift.proofArg) ∧
      LiftReduction Examples.Lift.source Examples.Lift.positiveCall Examples.Lift.reduct := by
  exact QuotientLift.checkedWitness V

theorem quotientLiftCounterexample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.Lift.source Examples.Lift.names env ∧
      StoreScoped (fun i => i < 2) Examples.Lift.call ∧
      (∀ t mode, Check Examples.Lift.source Examples.propSort t →
        ¬(t = Examples.Lift.carrier ∨ DefEq Examples.Lift.source t Examples.Lift.carrier mode)) ∧
      QuotientRows.Reduction Examples.Lift.source (Red Examples.Lift.source)
        (DefEq Examples.Lift.source) .lift Examples.Lift.call Examples.Lift.reduct ∧
      ¬ConLeche.Model.Rules.RedSem m.M (fun _ => 0) 2
        (term Examples.Lift.names id Examples.Lift.call) (term Examples.Lift.names id Examples.Lift.reduct) :=
  QuotientLift.counterexample V

theorem storeFrame (names : Names) (r : Reindexing) (e : Expr)
    (valid : StoreScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) :=
  frameOfValidStore names r e valid closed

-- Replacing the constructor major by an open Nat variable activates a stuck guard.
theorem recursorGuardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (buses : RecursorRows.Buses), Nonempty (ConLeche.Model.EnvModel V env) ∧
      EnvironmentAgreement source names env ∧ RecursorAgreement source ds names env ∧
      buses.stuck = Stuck source ∧ buses.infer = Infer source ∧ buses.red = Red source ∧
      names.constant 0 = ConLeche.natName ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      let nat := Expr.const 0 []
      let call := [Expr.lam nat nat, .const 1 [], Expr.lam nat (.lam nat (.bvar 0)), .fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      RecursorRows.Guard source ds buses call true ∧ Recursive.Full source ds (.stuck call true) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,_,⟨m⟩,IotaWitness.agrees,IotaWitness.recFacts,rfl,rfl,rfl,rfl,rfl,IotaWitness.stuck,
    Recursive.guardFact rfl rfl rfl IotaWitness.stuck⟩

-- An installed structure recursor fires on the eta expansion of an open variable.
theorem recursorEtaWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      ProjectionAgreement ds.toDeclarations names env ∧ StructureAgreement ds.toDeclarations names env ∧
      RecursorAgreement source ds names env ∧
      let u := Expr.const 0 []
      let call := [Expr.lam u u,.const 1 [],.fvar 0 u].foldl Expr.app (.const 2 [.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ IotaEtaReduction source ds call out ∧ call ≠ out ∧
      StructureEquality source ds.toDeclarations (.fvar 0 u) (.fvar 1 u) true ∧
      Recursive.Full source ds (.red call out) ∧ Recursive.Full source ds (.defeq (.fvar 0 u) (.fvar 1 u) true) := by
  exact ⟨_,_,_,_,_,EtaWitness.modeled V,EtaWitness.agrees,EtaWitness.projectionFacts,
    EtaWitness.structureFacts,EtaWitness.recFacts,EtaWitness.callScope,EtaWitness.fires,(fun h => nomatch h),
    EtaWitness.unitEquality,Recursive.etaFires EtaWitness.fires,
    Recursive.ofProjectionStructure (Recursive.structureStep EtaWitness.unitEquality)⟩

-- Fire the installed Eq.rec at an open proof, with Eq.refl as the fabricated major.
theorem recursorKWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (args : List Expr) (ty out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧
      EnvironmentAgreement source names env ∧ RecursorAgreement source ds names env ∧
      RecursorKAgreement source ds names env ∧ names.constant 2 = ConLeche.eqName.str "rec" ∧
      names.constant 1 = ConLeche.eqReflName ∧ args.length = 5 ∧
      let call := (args ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [.succ .zero,.succ .zero])
      StoreScoped (fun i => i < 1) call ∧ IotaKReduction source ds call out ∧ call ≠ out ∧
      Recursive.Full source ds (.stuck call true) ∧ Recursive.Full source ds (.red call out) := by
  obtain ⟨xs,ty,out,len,sc,fire,diff,stuck⟩ := KWitness.arguments
  exact ⟨_,_,_,_,xs,ty,out,KWitness.model V,KWitness.agrees,KWitness.recFacts,KWitness.kFacts,
    rfl,rfl,len,sc,fire,diff,stuck,Recursive.kFires fire⟩

-- Fire the zero rule of the installed Nat.rec with a constant Nat motive.
theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      RecursorAgreement source ds names env ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 1 = ConLeche.natZeroName ∧
      let nat := Expr.const 0 []
      let zero := Expr.const 1 []
      let call := [Expr.lam nat nat, zero, Expr.lam nat (.lam nat (.bvar 0)), zero].foldl
        Expr.app (.const 3 [.succ .zero])
      IotaReduction source ds call out ∧ call ≠ out ∧ Recursive.Full source ds (.red call out) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨IotaWitness.source,IotaWitness.ds,IotaWitness.names,LiteralWitness.target,_,⟨m⟩,
    IotaWitness.agrees,IotaWitness.recFacts,rfl,rfl,IotaWitness.fires,(fun h => nomatch h),Recursive.embedOrdinary IotaWitness.fires⟩

-- At the installed successor, the nonliteral major must use the NatSafe branch.
theorem recursorSuccessorWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : RecursorRows.Declarations) (names : Names) (env : ConLeche.Env)
      (out : Expr), Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      RecursorAgreement source ds names env ∧ names.constant 3 = ConLeche.natName.str "rec" ∧
      names.constant 2 = ConLeche.natSuccName ∧ source.natOpClass 2 = 15 ∧
      let nat := Expr.const 0 []
      let major := Expr.app (.const 2 []) (.fvar 0 nat)
      let call := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),major].foldl
        Expr.app (.const 3 [.succ .zero])
      let pred := [Expr.lam nat nat,.const 1 [],Expr.lam nat (.lam nat (.bvar 0)),.fvar 0 nat].foldl
        Expr.app (.const 3 [.succ .zero])
      IotaReduction source ds call out ∧ call ≠ out ∧
        Recursive.Full source ds (.red call pred) ∧ Recursive.Full source ds (.defeq call pred true) := by
  obtain ⟨m,_⟩ := LiteralWitness.targetModel V
  exact ⟨_,_,_,_,_,⟨m⟩,IotaWitness.succAgrees,IotaWitness.succFacts,rfl,rfl,rfl,
    IotaWitness.successorFires,(fun h => nomatch h),Recursive.NatConversion.succToPred,
    Recursive.NatConversion.successorEquality⟩

-- The same installed table supports comparing a variable with its constructor at its projection.
theorem structureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : ProjectionRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      ProjectionAgreement ds names env ∧ StructureAgreement ds names env ∧
      let a : Expr := .fvar 0 (.const 10 [])
      StructureEquality source ds a (.app (.const 9 []) (.proj 10 0 a)) true := by
  exact ⟨StructureModel.source,_,StructureModel.names,StructureModel.target,StructureModel.modeled V,
    StructureModel.agrees,StructureModel.projectionFacts,StructureModel.structureFacts,StructureModel.compares⟩

-- A checked application consumes a projection reduction through conversion.
theorem projectionConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : ProjectionRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement s n env ∧
      ProjectionAgreement ds n env ∧ ProjectionBodiesAgree ds n env ∧ StructureAgreement ds n env ∧
      let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
      let a := Expr.fvar 0 t
      let x := Expr.proj 10 0 (.app (.const 9 []) a)
      let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f x)
      let fn := Expr.fvar 3 (.pi (.app f a) (.sort .zero))
      Recursive.Provable s ds (.red x a) ∧ .app f x ≠ Expr.app f a ∧
      Recursive.Provable s ds (.defeq (.app f x) (.app f a) true) ∧
      StoreScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Provable s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨StructureModel.source,Examples.rowDeclarations.toDeclarations,StructureModel.names,StructureModel.target,StructureModel.modeled V,StructureModel.agrees,StructureModel.projectionFacts,StructureModel.bodiesAgree,StructureModel.structureFacts,?_⟩
  dsimp only
  let t := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
  let a := Expr.fvar 0 t
  let x := Expr.proj 10 0 (.app (.const 9 []) a)
  let f := Expr.fvar 1 (.pi t (.sort (.succ .zero)))
  have step : Recursive.Provable StructureModel.source Examples.rowDeclarations.toDeclarations (.red x a) := by
    apply Recursive.derive
    apply Recursive.Row.reduce
    apply Recursive.ProjectionStep.red_proj (step := Or.inl rfl)
    · refine ⟨9,0,1,2,0,[],[a],⟨rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl⟩,?_,?_,
        ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
      · exact .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))
      · exact .get_last [] _ _ rfl
    · exact ⟨rfl,rfl⟩
  have cmp := Recursive.compareReduction step
    (.shape_other a a [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl⟩
  have lifted := Recursive.compareArguments (t := .pi t (.sort (.succ .zero))) 1 cmp ⟨rfl,rfl⟩
  exact ⟨step,(fun h => nomatch h),lifted,by simp [StoreScoped,Expr.lbr,Expr.fvb],Recursive.checkConversion 2 lifted ⟨rfl,rfl⟩⟩

-- One declaration stream supplies data projections, structure eta and both string reductions.
-- The two projected proposition values distinguish the constructor applications in the chosen model.
theorem dataStructureWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env)
      (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement s n env ∧ ProjectionAgreement ds.toDeclarations n env ∧
      ProjectionBodiesAgree ds.toDeclarations n env ∧ StructureAgreement ds.toDeclarations n env ∧
      RecursorAgreement s ds n env ∧ Recursive.RecursorDomainAgreement s ds n env ∧
      RecursorKAgreement s ds n env ∧ QuotientLiftAgreement s n ∧ QuotientIndAgreement s n ∧
      (∀ nm ∈ [ConLeche.natName,ConLeche.eqName,ConLeche.listName,ConLeche.charName,
        ConLeche.stringName,n.constant 9,n.constant 10], (env.find? nm).isSome = true) ∧
      n.constant 0 = ConLeche.stringName ∧ n.constant 1 = ConLeche.stringOfListName ∧
      n.constant 8 = ConLeche.stringName.str "rec" ∧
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
      Recursive.Full s ds (.defeq x ctor true) ∧ Recursive.Full s ds (.red (.proj 0 0 (.strLit "λ")) chars) ∧
      Recursive.Full s ds (.red stringCall chars) ∧
      let U := (ConLeche.SetTheory.univ 0 : V)
      ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.unitSet] ≠
        ConLeche.SetModel.appList (m.M (n.constant 10) []) [U,U,ConLeche.SetTheory.unitSet,ConLeche.SetTheory.empty] := by
  obtain ⟨m⟩ := DataWitness.modeled V
  refine ⟨_,_,_,_,m,DataWitness.agrees,DataWitness.projectionFacts,DataWitness.bodiesAgree,
    DataWitness.structureFacts,DataWitness.recFacts,DataWitness.domainFacts,DataWitness.kFacts,
    DataWitness.liftFacts,DataWitness.indFacts,?_,rfl,rfl,rfl,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    by simp [StoreScoped,Expr.lbr,Expr.fvb],by simp [StoreScoped],
    by simp [StoreScoped,Expr.lbr,Expr.fvb],by simp [StoreScoped],by simp [StoreScoped],
    DataWitness.secondField,DataWitness.nestedProjection,
    DataWitness.underLambda,DataWitness.compares,DataWitness.stringFieldRed,DataWitness.stringComputes,
    DataWitness.distinctPairs m⟩
  intro nm hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- And.rec eliminates into Type, the result is Prop itself, and the second proof field projects.
theorem andEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement s n env ∧
      ProjectionAgreement ds.toDeclarations n env ∧ ProjectionBodiesAgree ds.toDeclarations n env ∧
      StructureAgreement ds.toDeclarations n env ∧ RecursorAgreement s ds n env ∧
      Recursive.RecursorDomainAgreement s ds n env ∧ RecursorKAgreement s ds n env ∧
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
      Recursive.Full s ds (.stuck stuckCall true) ∧ Recursive.Full s ds (.defeq wrapped stuckCall true) ∧
      StoreScoped (fun i => i < 7) app ∧ Recursive.Full s ds (.check app prop) := by
  exact ⟨_,_,_,_,AndWitness.modeled V,AndWitness.agrees,AndWitness.projectionFacts,AndWitness.bodiesAgree,
    AndWitness.structureFacts,AndWitness.recFacts,AndWitness.domainFacts,AndWitness.kFacts,rfl,rfl,rfl,
    AndWitness.computes,AndWitness.secondProjection,Recursive.GuardConversion.stuck,Recursive.GuardConversion.converts,
    by simp [StoreScoped,Expr.lbr,Expr.fvb],Recursive.GuardConversion.checks⟩

-- Reducing Nat.rec and its beta redexes exposes the function type needed by Check.
theorem recursorConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : RecursorRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement s n env ∧
      ProjectionAgreement ds.toDeclarations n env ∧ ProjectionBodiesAgree ds.toDeclarations n env ∧
      StructureAgreement ds.toDeclarations n env ∧ RecursorAgreement s ds n env ∧
      Recursive.RecursorDomainAgreement s ds n env ∧ RecursorKAgreement s ds n env ∧ n.constant 3 = ConLeche.natName.str "rec" ∧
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
  exact ⟨_,_,_,_,⟨m⟩,IotaWitness.agrees,Recursive.NatConversion.projectionFacts,Recursive.NatConversion.bodyFacts,
    Recursive.NatConversion.structureFacts,IotaWitness.recFacts,Recursive.NatConversion.domainFacts,Recursive.NatConversion.kFacts,rfl,rfl,rfl,
    Recursive.NatConversion.innerToZero,Recursive.NatConversion.nested,Recursive.NatConversion.result,(fun h => nomatch h),(fun h => nomatch h),Recursive.NatConversion.reduce _ rfl (.inl rfl),
    Recursive.NatConversion.betas,Recursive.NatConversion.converts,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    Recursive.NatConversion.checks⟩

-- An application checks its argument by comparing a structure variable with its eta expansion.
theorem structureConversionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Environment) (ds : ProjectionRows.Declarations) (n : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement s n env ∧
      ProjectionAgreement ds n env ∧ ProjectionBodiesAgree ds n env ∧ StructureAgreement ds n env ∧
      let a := Expr.fvar 0 (.const 10 [])
      let b := Expr.app (.const 9 []) (.proj 10 0 a)
      let f := Expr.fvar 1 (.pi (.const 10 []) (.sort (.succ .zero)))
      let arg := Expr.fvar 2 (.app f a)
      let fn := Expr.fvar 3 (.pi (.app f b) (.sort .zero))
      a ≠ b ∧ Recursive.Provable s ds (.defeq a b true) ∧
      StoreScoped (fun i => i < 4) (.app fn arg) ∧
      Recursive.Provable s ds (.check (.app fn arg) (.sort .zero)) := by
  refine ⟨_,_,_,_,StructureModel.modeled V,StructureModel.agrees,StructureModel.projectionFacts,
    StructureModel.bodiesAgree,StructureModel.structureFacts,?_⟩
  dsimp only
  have step := Recursive.structureStep StructureModel.compares
  exact ⟨(fun h => nomatch h),step,by simp [StoreScoped,Expr.lbr,Expr.fvb],
    Recursive.checkConversion 2 (Recursive.compareArguments (t := .pi (.const 10 []) (.sort (.succ .zero))) 1 step ⟨rfl,rfl⟩) ⟨rfl,rfl⟩⟩

-- The installed field body supports both grades of projection typing of a structure variable.
theorem projectionTypingWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : ProjectionRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      ProjectionAgreement ds names env ∧ ProjectionBodiesAgree ds names env ∧
      ∀ full, ProjectionTyping source ds full (.proj 10 0 (.fvar 0 (.const 10 [])))
        (.pi Examples.propSort (.pi (.bvar 0) (.bvar 1))) := by
  exact ⟨_,_,_,_,StructureModel.modeled V,StructureModel.agrees,StructureModel.projectionFacts,
    StructureModel.bodiesAgree,StructureModel.typesProjection⟩

-- A modeled one-field structure projects the argument of its constructor.
theorem projectionWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (ds : ProjectionRows.Declarations) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      ProjectionAgreement ds names env ∧
      let x : Expr := .fvar 0 (.pi Examples.propSort (.pi (.bvar 0) (.bvar 1)))
      ProjectionReduction source ds (.proj 10 0 (.app (.const 9 []) x)) x := by
  exact ⟨StructureModel.source,_,StructureModel.names,StructureModel.target,StructureModel.modeled V,
    StructureModel.agrees,StructureModel.projectionFacts,StructureModel.projects⟩

theorem soundness (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (r : Reindexing) :
    (∀ ds : RecursorRows.Declarations, ProjectionAgreement ds.toDeclarations names env →
      ProjectionBodiesAgree ds.toDeclarations names env → StructureAgreement ds.toDeclarations names env →
      RecursorAgreement source ds names env → Recursive.RecursorDomainAgreement source ds names env →
      RecursorKAgreement source ds names env → QuotientLiftAgreement source names →
      QuotientIndAgreement source names → Recursive.FullClaims V source ds names env m φ r) ∧
    (∀ ds, ProjectionAgreement ds names env → ProjectionBodiesAgree ds names env →
      StructureAgreement ds names env → Recursive.Claims V source ds names env m φ r) ∧
    Claims V source names env m φ r ∧
      (QuotientLiftAgreement source names → ∀ e out, LiftReduction source e out →
        Scoped r.available e → ConLeche.Model.Rules.RedSem m.M φ r.depth
          (term names r.index e) (term names r.index out)) ∧
      (QuotientIndAgreement source names → ∀ e out,
        QuotientRows.Reduction source (Red source) (DefEq source) .ind e out →
        ConLeche.Model.Rules.RedSem m.M φ r.depth (term names r.index e) (term names r.index out)) ∧
      (∀ ds, ProjectionAgreement ds names env → ∀ e out, ProjectionReduction source ds e out →
        ConLeche.Model.Rules.RedSem m.M φ r.depth (term names r.index e) (term names r.index out)) ∧
      (∀ ds, ProjectionAgreement ds names env → StructureAgreement ds names env →
        ∀ a b mode, StructureEquality source ds a b mode → Scoped r.available a → Scoped r.available b →
        ConLeche.Model.Rules.DefEqSem m.M φ r.depth (term names r.index a) (term names r.index b)) ∧
      (∀ ds, RecursorAgreement source ds names env → ∀ e out, IotaReduction source ds e out →
        ConLeche.Model.Rules.RedSem m.M φ r.depth (term names r.index e) (term names r.index out)) ∧
      UniverseSupport names φ ∧
      (∀ ds, ProjectionAgreement ds names env → ProjectionBodiesAgree ds names env →
        ∀ full e out, ProjectionTyping source ds full e out → Scoped r.available e →
        ConLeche.Model.Rules.InferSem m.M φ (if full then .full else .io) r.depth
          (term names r.index e) (term names r.index out)) ∧
      (∀ ds, RecursorAgreement source ds names env → RecursorKAgreement source ds names env →
        ∀ e out, IotaKReduction source ds e out → Scoped r.available e →
        ConLeche.Model.Rules.RedSem m.M φ r.depth (term names r.index e) (term names r.index out)) ∧
      (∀ ds, RecursorAgreement source ds names env → ProjectionAgreement ds.toDeclarations names env →
        StructureAgreement ds.toDeclarations names env → ∀ e out, IotaEtaReduction source ds e out →
        Scoped r.available e →
        ConLeche.Model.Rules.RedSem m.M φ r.depth (term names r.index e) (term names r.index out)) := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  refine ⟨fun _ pa ba st ra da ka ql qi => Recursive.fullClaims m facts pa ba st ra da ka ql qi r,
    fun _ pa ba st => Recursive.claims m facts pa ba st r,?_,fun pin _ _ h => LiftProof.sound m facts pin w φ h,
    fun pin _ _ h => QuotientProof.indSound m φ facts pin r.index r.depth h,
    fun _ pa _ _ h => ProjectionProof.sound m facts pa w h,
    fun _ pa st _ _ _ h => StructureProof.sound m facts pa st r h,
    fun _ ra _ _ h => RecursorProof.sound m facts ra w h,?_,
    fun _ pa ba _ _ _ h => ProjectionProof.typing m facts pa ba w h,
    fun _ ra ka _ _ h => RecursorProof.kSound m facts ra ka w h,
    fun _ ra pa sa _ _ h => RecursorProof.etaSound m facts ra pa sa w h⟩
  · exact ⟨fun _ _ h _ => redSound m facts r.index r.depth h,
    fun _ _ _ h => eqSem m facts h w,
    fun _ _ h sc => (checkSem m facts h w sc).1,
    fun _ _ h sc => (inferSem m facts h w sc).1⟩

  · exact ⟨fun _ h => zeroEval names φ h, fun _ h => positiveEval names φ h,
      fun _ _ h => parameterArray h⟩

theorem soundnessAtDepth (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (facts : EnvironmentAgreement source names env) (depth : Nat) :
    Claims V source names env m φ
      ⟨fun i => i < depth, id, depth, fun _ h => h, fun _ _ _ _ h => h⟩ := by
  exact (soundness V source names env m φ facts _).2.2.1

theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      Red source (.const 0 []) (.sort .zero) ∧
      Check source (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Infer source (.const 0 []) (.sort (.succ .zero)) ∧
      DefEq source (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Check source (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      StoreScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) :=
  witnessDerivations V

theorem primitiveOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement Examples.primitiveEnv names env ∧ EnvironmentAgreement Examples.fallbackEnv names env ∧
      Red Examples.fallbackEnv (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
        (.app (.app Examples.fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      m.M (names.constant 6) [] ≠ m.M (names.constant 7) [] ∧
      Red Examples.primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) ∧
      Red Examples.primitiveEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) ∧
      Red Examples.primitiveEnv (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  PrimitiveWitness.installed V

theorem divisionOperationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
      (slot provider : Nat) (ty : Expr),
      EnvironmentAgreement source names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Red source (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
      ConLeche.SetTheory.app (ConLeche.SetTheory.app (m.M (names.constant slot) [])
        (ConLeche.SetTheory.vnat 7)) (ConLeche.SetTheory.vnat 2) = ConLeche.SetTheory.vnat 3 :=
  DivisionWitness.installed V

theorem naturalLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement source names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.natLit 16777216) (.const 0 []) ∧ Infer source (.natLit 0) (.const 0 []) ∧
      Red source (.natLit 0) (.const 1 []) ∧ Red source (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  LiteralWitness.modelWithLiterals V

theorem stringLiteralWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement source names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.strLit "λ") (.const 0 []) ∧
      ∃ arg, DefEq source (.strLit "λ") (.app (.const 1 []) arg) true :=
  StringWitness.stringPackage V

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
    (noFree : e.fvb = 0) : ¬Check source e (.pi (.sort .zero) (.bvar 0)) := by
  intro derivation
  have closed : e.lbr = 0 := by
    cases derivation <;> first | exact (by assumption : closedPair _ _).1 | rfl
  let φ : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFree
  have sem := (soundnessAtDepth V source names env m φ facts 0).2.2.1 _ _ derivation sc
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
        | structureEq step => cases step
        | reduce step => cases step
  let φ : ConLeche.Name → Nat := fun _ => 0
  let tr := term names id e
  have sc : Scoped (fun i => i < 0) e := closedScope e noFree
  let r : Reindexing := ⟨fun i => i < 0,id,0,fun _ h => h,fun _ _ _ _ h => h⟩
  have sem := ((soundness V source names env m φ facts r).1 ds pa ba st ra da ka ql qi).2.2.1 _ _ derivation sc
  obtain ⟨frame, leaves⟩ := closedFrame names id 0 e noFree closed
  have placed : ConLeche.Sem.FvarsOk m.M φ ConLeche.σ₀ tr := by
    intro l hl
    have := leaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at this
  have mem := ((sem frame).2.2 ConLeche.σ₀ placed).2.2
  change _ ∈ˢ ConLeche.SetModel.piV (univ 0) (fun x : V => x) at mem
  exact not_mem_empty _ (ConLeche.SetModel.app_mem_piV mem (empty_mem_univ 0))

end VLean.CoreSoundness
