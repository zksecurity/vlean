/-
Planned public nested admission: the relaxed certificate. Rust has not
implemented this replacement; the current circuit still compiles a private
mutual block. This module does not change admission.

Encoding, views and declared names are those of `NestedPublicLayout`. Every
typing, normalization and comparison judgment is read at one of six fixed
stage bundles, never at a stage or view chosen by a field:

* `beforeBundle`: the formers' types, at the preceding source view;
* `formerBundle`: constructor types, index binders, class pins and the
  positivity walk, at the view holding the formers;
* `ctorRowBundle`: class selection of recorded rows, at the view holding
  the formers and constructors;
* `ctorRecBundle`: stream and generated recursor types, at that same view
  with the recursors' universe names;
* `rulesBundle`: generated right-hand sides, at that view extended by the
  generated recursor constants, whose types are the computed ones;
* `streamBundle`: the stream comparison, at the same view; the checker's
  stream environment has the same constants and types, with rules.

Literal leaves always read `before.1`. The witness extends the layout's by
the walked constructor data, the generated types and the generated
right-hand sides; each is fixed by the fields below. Annotation roles are a
parameter, expected to be the preceding history's authenticated arities.
-/
import Spec.Rules.Families.NestedPublicLayout
import Spec.Rules.Families.NestedPublicReadings
import Spec.Rules.Families.NestedPublicSelection
import Spec.Rules.Families.NestedPublicStreamComparison
import Spec.Rules.Families.NestedPublicPositiveWalk

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## Stage bundles -/

/-- A stage, the universe names of its encoded terms and the view its lookups read. -/
structure StageBundle where
  stage : Context
  formals : List ConLeche.Name
  view : ConLeche.Env

def StageBundle.infer (source : Environment) (b : StageBundle) (d : Nat)
    (e type : ConLeche.Expr) : Prop :=
  InferAt source b.stage b.formals b.view d e type

def StageBundle.compare (b : StageBundle) (d : Nat) (x y : ConLeche.Expr) : Prop :=
  CompareAt b.stage b.formals b.view d x y

def StageBundle.streamCompare (source : Environment) (b : StageBundle) (d : Nat)
    (x y : ConLeche.Expr) : Prop :=
  StreamCompareAt source b.stage b.formals b.view d x y

/-- The generated recursor constants: the stream records' names and universe names at the
computed generated types. -/
def generatedConsts (recs : List ConLeche.RecShape) (gtys : List ConLeche.Expr) :
    List ConLeche.ConstantVal :=
  (recs.zip gtys).map fun q => { q.1.cvR with type := q.2 }

/-- A view extended by type-only entries for the generated recursor constants. -/
def generatedView (base : ConLeche.Env) (cvs : List ConLeche.ConstantVal) : ConLeche.Env :=
  ⟨base.consts ++ cvs.map ConLeche.ConstantInfo.thmInfo, base.tables⟩

/-! ## The witness -/

structure RelaxedWitness extends Witness where
  /-- per class and constructor, the walked constructor datum read by the generator -/
  data : List (List ConLeche.Expr)
  /-- per stream record, the generated type -/
  gtys : List ConLeche.Expr
  /-- per stream record, the generated right-hand sides -/
  gens : List (List ConLeche.Expr)

section Bundles
variable {before : Context} {groups : List SourceGroup}

def beforeBundle (src : Sources before groups) (p : PublicBlock) : StageBundle :=
  ⟨before, formals p.original.numUniverses, src.environment⟩

def formerBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock) : StageBundle :=
  ⟨formerStage before p roles, formals p.original.numUniverses, formerView src p⟩

def ctorRowBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock) : StageBundle :=
  ⟨ctorStage before p roles, formals p.original.numUniverses, ctorView src p⟩

def ctorRecBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock) : StageBundle :=
  ⟨ctorStage before p roles, recursorFormals p.original, ctorView src p⟩

def rulesBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : StageBundle :=
  ⟨ruleStage before p roles, recursorFormals p.original,
    generatedView (ctorView src p) (generatedConsts (shape p w.sort).recs w.gtys)⟩

def streamBundle (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : StageBundle :=
  rulesBundle roles src p w

/-- The positivity context: block data, and lookups of outside containers in the source view. -/
def relaxedCtx (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) :
    ConLeche.NestCtx :=
  (shape p w.sort).nestCtx w.params src.environment.find?

/-- The row predicate of the walk: class selection at the constructors' view. -/
def RelaxedRows (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) : ConLeche.NestCtorNf → Prop :=
  RowSelectAt before.1 (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).formals
    (ctorRowBundle roles src p).view (shape p w.sort) w.gen w.read w.classes

end Bundles

/-! ## Stage certificates -/

/-- One constructor (con-leche's `checkSumCtor`): typed, its result and opened fields read
literally, and its fields' sorts. Constant resolution follows from the typing. -/
structure CtorCertAt (source : Environment) (b : StageBundle) (sh : ConLeche.BlockShape)
    (ms : ConLeche.MemberShape) (cvC : ConLeche.ConstantVal) (nF : Nat) : Prop where
  typed : ∃ u, b.infer source 0 cvC.type (.sort u)
  strip : ∃ pre cbody, cvC.type.stripPis (sh.nP + nF) = some (pre, cbody) ∧
    cbody.getAppFn = .const ms.cvT.name (sh.lps.map .param) ∧
    cbody.getAppArgs.length = sh.nP + ms.nIdx ∧
    cbody.getAppArgs.take sh.nP = ConLeche.structPsAt nF sh.nP
  opened : ∃ ps rest tbody xs resid,
    ConLeche.openPisAtFvars sh.nP cvC.type 0 = some (ps, rest) ∧
    ConLeche.openPisAtFvars sh.nP ms.cvT.type 0 = some (ps, tbody) ∧
    ConLeche.openPisAtFvars nF rest sh.nP = some (xs, resid) ∧
    resid.getAppFn = .const ms.cvT.name (sh.lps.map .param) ∧ resid.getAppArgs.take sh.nP = ps ∧
    resid.getAppArgs.length = sh.nP + ms.nIdx ∧
    FieldsAt source b.stage b.formals b.view sh.isProp sh.large sh.resSort sh.nP xs
      (resid.getAppArgs.drop sh.nP)

/-- An outside class's parameters, typed and spine-checked against its stored family. -/
def PinsAt (source : Environment) (b : StageBundle) (fe : ConLeche.FEnv) (d : Nat)
    (M : ConLeche.TargetMajor) : Prop :=
  M.member = none →
    (∀ a ∈ M.ds, ∃ ty, b.infer source d a ty) ∧
    ∃ cv caps, fe.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length ∧ ConLeche.formerDefHeaded cv = false ∧
      SpineAt source b.stage b.formals b.view d (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds

/-- A stream record's type against its generated type, as the stream comparison reads them:
closed, typed, and both telescopes opened `n` deep at their own variables, each domain and the
residues compared. -/
structure RecTypeAt (source : Environment) (b : StageBundle) (lps : List ConLeche.Name) (n : Nat)
    (s g : ConLeche.Expr) : Prop where
  closed : s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true
  typed : ∃ u, b.infer source 0 s (.sort u)
  opened : ∃ sfvs srest gfvs grest,
    ConLeche.openPisAtFvars n s 0 = some (sfvs, srest) ∧
    ConLeche.openPisAtFvars n g 0 = some (gfvs, grest) ∧
    (∀ j, j < n → ∃ x y, sfvs[j]? = some x ∧ gfvs[j]? = some y ∧
      b.streamCompare source j x.fvarTypeD y.fvarTypeD) ∧
    b.streamCompare source n srest grest

/-- A stream right-hand side against its generated one: closed, both typed, their types and the
terms compared. -/
structure RuleAgreeAt (source : Environment) (b : StageBundle) (lps : List ConLeche.Name)
    (s g : ConLeche.Expr) : Prop where
  closed : s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    s.allLevelParamsDefined lps = true
  typed : ∃ ts tg, b.infer source 0 s ts ∧ b.infer source 0 g tg ∧
    b.streamCompare source 0 ts tg ∧ b.streamCompare source 0 s g

/-! ## The certificate -/

/-- **The relaxed public nested certificate** of block `p` after `before`, with source view `src`
over the preceding public groups `groups`, annotation roles `annotations` and witness `w`,
publishing `after`. -/
structure RelaxedCertificate (roles : Roles) (annotations : Nat → Option Nat)
    (groups : List SourceGroup) (before : Context) (p : PublicBlock) (src : Sources before groups)
    (w : RelaxedWitness) (after : Context) : Prop where
  -- structure, names and freshness
  originals : p.original.members ≠ []
  nested : p.auxiliary ≠ []
  fresh : (p.constants.map (·.index)).Nodup ∧ ∀ c ∈ p.constants,
    before.1.slotPrivate c.index = false ∧ ∀ u t q, ¬before.1.constType c.index u t q
  names : (p.constants.map (·.name)).Nodup
  originalNames : ∀ m ∈ p.original.members,
    m.recursor.name = m.former.name.str "rec" ∧ m.isK = false
  auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
    a.constant.name = first.former.name.str ("rec_" ++ toString (i+1))
  -- stored-term bounds
  bounds : (∀ e ∈ p.original.formers ++ p.original.constructors,
      Syntax p.original.numUniverses e.constant.type) ∧
    ∀ r ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
      ∀ row ∈ r.rules, Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs
  -- literal readings of the stored terms
  formerTelescopes : ∀ m ∈ p.original.members, ∃ ds u,
    fieldPiSpine m.former.type = (ds, .sort u) ∧ ds.length = p.original.numParams + m.numIndices
  recursiveFlag : p.original.recursive = syntacticRecursive p.original
  ctorHeads : ∀ m ∈ p.original.members, ∀ k ∈ m.ctors, ∃ body args,
    PiTail k.type (p.original.numParams + k.numFields) body ∧
    Spine body (.const m.former.index (universes p.original.numUniverses 0)) args
  originalMajors : ∀ m ∈ p.original.members, ∃ dom body args,
    PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index (universes p.original.numUniverses p.original.large.toNat)) args ∧
    args.take p.original.numParams = leadingParams p.original.numParams (p.recPrefix + m.numIndices)
  auxRules : ∀ a ∈ p.auxiliary, ∃ g ∈ groups, ∃ m ∈ g.members, ∃ dom body us args,
    PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index us) args ∧
    m.former.index ∉ p.original.members.map (·.former.index) ∧
    a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
    ∀ (j : Nat) row k, a.rules[j]? = some row → m.ctors[j]? = some k →
      ∃ q, before.2.ctorData k.index g.numParams row.numFields q
  ruleKeys : ∀ r ∈ p.recursors, (r.rules.map (·.ctor)).Nodup
  -- the formers, at the preceding view
  formersTyped : ∀ m ∈ (shape p w.sort).members, ∃ u,
    (beforeBundle src p).infer before.1 0 m.cvT.type (.sort u)
  formersSort : ∀ m ∈ (shape p w.sort).members, ∃ ds,
    m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) = some (ds, .sort w.sort)
  parameters : w.params.length = (shape p w.sort).nP
  opened : ∀ m ∈ (shape p w.sort).members, ∃ body,
    ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 = some (w.params, body)
  indices : ∀ m ∈ (shape p w.sort).members, ∃ tfvs trest,
    ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
    ∀ (k : Nat) fv, (tfvs.drop (shape p w.sort).nP)[k]? = some fv →
      ∃ u, (formerBundle roles src p).infer before.1 ((shape p w.sort).nP + k) fv.fvarTypeD (.sort u)
  -- the constructors, at the formers' view
  ctors : ∀ m ∈ (shape p w.sort).members, ∀ c ∈ m.ctors,
    CtorCertAt before.1 (formerBundle roles src p) (shape p w.sort) m c.1 c.2
  -- the classes, read and resolved in the source view
  classRead : ConLeche.classRead (shape p w.sort).nP
    (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)) (shape p w.sort).recs
      = some w.read
  classScopes : ∀ key ∈ w.read.classes, ((ConLeche.classKeyCanon w.params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ (shape p w.sort).nP)) = true
  classCount : w.read.classes.length = w.classes.length
  classes : ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
    MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
      (ConLeche.classKeyCanon w.params key) M ∧
    PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
      (shape p w.sort).nP M
  memberClasses : (List.range (shape p w.sort).k).all
    (fun t => (w.classes.filter (·.member == some t)).length == 1) = true
  -- declared occurrence sites stay literal
  rootSites : RootSites (shape p w.sort) (relaxedCtx src p w) w.holes
  -- positivity: the root frame and every outside class's seed, every row selected
  root : RootCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
    (formerBundle roles src p).view (RelaxedRows roles src p w) (shape p w.sort)
    (relaxedCtx src p w) w.params w.holes
  seeds : ∀ seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes,
    SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
      (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) seed
  -- the generator input over the walked data
  generated : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read
    w.data = some w.gen
  nestedClass : (shape p w.sort).recs.any (fun rc => !(rc.tgt < (shape p w.sort).k)) = true
  largeAllowed : (shape p w.sort).large = false ∨
    ConLeche.blockLargeElimAllowed (shape p w.sort) true = true
  agree : w.classes.map stripM = w.gen.cls.map stripM
  slots : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] →
    ∃ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read c x.cv.name = .ok (s, ihs)
  kinds : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] → x.kinds.length = x.nF
  minors : (w.read.slots.filter ConLeche.ClassSlot.isMinor).length = (w.gen.ctors.map List.length).sum
  records : (shape p w.sort).recs.length = w.read.recCls.length
  generatedLengths : w.gtys.length = (shape p w.sort).recs.length ∧
    w.gens.length = (shape p w.sort).recs.length
  -- the stream's recursor types and the generated ones, at the constructors' view
  streamTyped : ∀ rc ∈ (shape p w.sort).recs, ∃ u,
    (ctorRecBundle roles src p).infer before.1 0 rc.cvR.type (.sort u)
  generatedTypes : ∀ (r : Nat) rc c t, (shape p w.sort).recs[r]? = some rc →
    w.read.recCls[r]? = some c → w.gtys[r]? = some t →
    (rc.tgt = (w.gen.cls.getD c default).member.getD (shape p w.sort).k ∧
      rc.rP = w.gen.nP + w.gen.slots.length ∧ rc.mI = rc.rP + (w.gen.cls.getD c default).nIdx) ∧
    ConLeche.classGenRecTy w.gen c = some t ∧
    t.looseBVarsBounded 0 = true ∧ t.hasFvar = false ∧
    t.allLevelParamsDefined rc.cvR.levelParams = true ∧
    (∃ u, (ctorRecBundle roles src p).infer before.1 0 t (.sort u)) ∧
    (ctorRecBundle roles src p).compare 0 rc.cvR.type t
  -- the generated right-hand sides, at the view holding the generated recursors
  generatedRules : ∀ (r : Nat) rc c gens, (shape p w.sort).recs[r]? = some rc →
    w.read.recCls[r]? = some c → w.gens[r]? = some gens →
    (w.gen.ctors.getD c []).length = gens.length ∧
    ∀ (j : Nat) x g, (w.gen.ctors.getD c [])[j]? = some x → gens[j]? = some g →
      ConLeche.classGenRule w.gen
          (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
          (rc.cvR.levelParams.map .param) c x = some g ∧
      g.looseBVarsBounded 0 = true ∧ g.hasFvar = false ∧
      g.allLevelParamsDefined rc.cvR.levelParams = true ∧
      (∃ rbs body, g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) = some (rbs, body) ∧
        ∀ b ∈ rbs, ResolvesAt before.1 (ctorView src p) b) ∧
      ∃ ty, (rulesBundle roles src p w).infer before.1 0 g ty
  -- the stream comparison against the generated family
  recursorK : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.isK = ConLeche.recKExpected (shape p w.sort) (w.classes.getD c default)
  ruleShapes : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.rules.map (fun r => (r.ctor, r.nfields)) =
      (w.classes.getD c default).ctors.map (fun x => (x.1.name, x.2))
  majorsFire : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    ConLeche.streamNestedOk rc.cvR.type rc.mI rc.rP
      (ConLeche.generatedFire (w.classes.getD c default) rc.rP) = true
  ruleBinders : ∀ rc ∈ (shape p w.sort).recs, ∀ r ∈ rc.rules,
    (r.rhs.stripLams (rc.rP + r.nfields)).isSome = true
  streamTypes : ∀ (r : Nat) rc t, (shape p w.sort).recs[r]? = some rc → w.gtys[r]? = some t →
    rc.cvR.type = t ∨
      RecTypeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams (rc.mI + 1) rc.cvR.type t
  streamRules : ∀ (r : Nat) rc gens, (shape p w.sort).recs[r]? = some rc → w.gens[r]? = some gens →
    rc.rules.length = gens.length ∧
    ∀ (j : Nat) rule g, rc.rules[j]? = some rule → gens[j]? = some g →
      rule.rhs = g ∨ RuleAgreeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams rule.rhs g
  -- projections and the installed stream records' iota readings
  tables : ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables
  projections : ∀ t ∈ w.tables, ProjectionAt before.1 (ctorView src p) t
  iota : ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
    RulePartsAt annotations
      ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
      rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc }
  -- publication
  publication : after = p.published before roles

end VLean.Core.Families.Nested.PublicCheck
