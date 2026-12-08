/-
Planned public nested admission: the certificate. Rust has not implemented
this replacement; the current circuit still compiles a private mutual block.

The block is read through a fixed encoding: constant `i` is named
`.num .anonymous i`, a former or constructor uses the positional universe
names `formals n`, and a recursor `recursorFormals` (a fresh elimination
parameter first when large). Declared names enter only through the name
fields below, which compare the circuit's stored names.

Lookups go through finite views: the authenticated `Sources` of the
preceding context, extended by the block's own encoded entries at the stage
that sees them (formers for constructor types, formers and constructors for
recursor types, all three for rules). Weak-head normality of a walked field
is `Inert` at `formerStage` of its raw preimage.

The witness `w` is fully determined by the block, `before` and `src`: its
sort and parameters by the former telescopes, its holes by `nestHoles`, its
class reading by `classRead`, its classes by `MajorLiteral`, its generator
input by `pubGen` and its projection tables by `blockTables`.
-/
import Spec.Rules.Families.NestedPublicGenerator
import Spec.Rules.Families.NestedPublicSites
import Spec.Rules.Families.Opening

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## Encoding the block -/

def motiveName : ConLeche.Name := .str .anonymous "motive"

/-- A recursor's universe names: the elimination parameter first when large, so raw index 0
is the motive's universe and raw index `i+1` the block's `i`. -/
def recursorFormals (b : Block) : List ConLeche.Name :=
  if b.large then motiveName :: formals b.numUniverses else formals b.numUniverses

def encodeConstant (ps : List ConLeche.Name) (c : Constant) : ConLeche.ConstantVal :=
  ⟨indexNames.constant c.index, ps, encode ps c.type⟩

/-- The encoded block at result sort `s`, as con-leche's reader lays it out. An original
member's recursor targets that member; an auxiliary recursor targets no member. -/
def shape (p : PublicBlock) (s : ConLeche.Level) : ConLeche.BlockShape :=
  let b := p.original
  let ps := formals b.numUniverses
  let rs := recursorFormals b
  { members := b.members.map fun m =>
      { cvT := encodeConstant ps m.former, declared := encodeConstant ps m.former,
        nIdx := m.numIndices,
        ctors := m.ctors.map fun k => (encodeConstant ps k.toConstant, k.numFields) }
    recs := p.recursors.zipIdx.map fun (r, i) =>
      { cvR := encodeConstant rs r.constant, rP := p.recPrefix, mI := p.recPrefix + r.numIndices,
        tgt := min i b.members.length,
        rules := r.rules.map fun row =>
          { ctor := indexNames.constant row.ctor, nfields := row.numFields, fire := .plain,
            rhs := encode rs row.rhs },
        isK := false }
    nP := b.numParams
    elim := if b.large then motiveName else .anonymous
    resSort := s
    large := b.large
    isProp := ConLeche.Level.isEquiv s .zero == some true }

/-! ## Stage views -/

def formerView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView src.environment (formals p.original.numUniverses)
    (p.original.formers.map (·.constant))

def ctorView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView src.environment (formals p.original.numUniverses)
    ((p.original.formers ++ p.original.constructors).map (·.constant))

def ruleView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView (ctorView src p) (recursorFormals p.original) (p.recursors.map (·.constant))

/-! ## Public syntax readings -/

def mentionsAny (slots : List Nat) : Expr → Bool
  | .const c _ => slots.contains c
  | .fvar _ t => mentionsAny slots t
  | .app a b | .lam a b | .pi a b => mentionsAny slots a || mentionsAny slots b
  | .letE t v b => mentionsAny slots t || mentionsAny slots v || mentionsAny slots b
  | .proj c _ t => slots.contains c || mentionsAny slots t
  | _ => false

def piDomainsMention (slots : List Nat) : Expr → Bool
  | .pi a b => mentionsAny slots a || piDomainsMention slots b
  | _ => false

def syntacticRecursive (b : Block) : Bool :=
  b.members.any fun m => m.ctors.any fun c =>
    piDomainsMention (b.members.map (·.former.index)) c.type

/-- The variables the leading parameters have at a major binder after `mi` binders. -/
def leadingParams (np mi : Nat) : List Expr :=
  (List.range np).map fun j => .bvar (mi - 1 - j)

/-! ## The witness -/

structure Witness where
  sort : ConLeche.Level
  params : List ConLeche.Expr
  holes : List ConLeche.Expr
  read : ConLeche.ClassRead
  classes : List ConLeche.TargetMajor
  gen : ConLeche.ClassGen
  tables : List ConLeche.ProjTable

/-! ## Stage certificates over the encoded block -/

/-- One constructor at the formers' view (con-leche's `checkSumCtor`, literally). -/
structure CtorCert (env : ConLeche.Env) (sh : ConLeche.BlockShape) (ms : ConLeche.MemberShape)
    (cvC : ConLeche.ConstantVal) (nF : Nat) : Prop where
  typed : ∃ u, Infer env 0 cvC.type (.sort u)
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
    (∀ x ∈ xs, x.fvarTypeD.constsResolve env = true) ∧
    (∀ e ∈ resid.getAppArgs.drop sh.nP, e.constsResolve env = true) ∧
    FieldsLiteral env sh.isProp sh.large sh.resSort sh.nP xs (resid.getAppArgs.drop sh.nP)

structure ProjectionCert (env : ConLeche.Env) (t : ConLeche.ProjTable) : Prop where
  bodies : t.bodies.size = t.numFields
  scopes : t.bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined t.levelParams &&
    b.constsResolve env && b.looseBVarsBounded (t.numParams+1)) = true
  former : (env.find? t.structName).isSome = true
  fresh : (env.findTable? t.structName).isNone = true

structure RuleParts (find? : ConLeche.Name → Option ConLeche.ConstantInfo) (cv : ConLeche.ConstantVal)
    (major pre i : Nat) (rl : ConLeche.RecRule) : Prop where
  parts : ∃ cvj np nf parent minor ctor,
    ConLeche.iotaPartsOf cv major pre i rl = some minor ∧
    find? rl.ctor = some (.ctorInfo cvj np nf parent) ∧
    ConLeche.iotaPartsAt cvj np major pre rl = some ctor ∧
    ConLeche.iotaPartsRel find? cvj np cv rl minor ctor = true

/-! ## The certificate -/

/-- **The public nested certificate** of block `p` after `before`, with source view `src`
over the preceding public groups `groups` and witness `w`, publishing `after`. -/
structure PublicCertificate (roles : Roles) (groups : List SourceGroup) (before : Context)
    (p : PublicBlock) (src : Sources before groups) (w : Witness) (after : Context) : Prop where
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
  -- an auxiliary recursor eliminates a stored outside family; its rules are that family's
  -- constructors, in order, at their stored field counts
  auxRules : ∀ a ∈ p.auxiliary, ∃ g ∈ groups, ∃ m ∈ g.members, ∃ dom body us args,
    PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index us) args ∧
    m.former.index ∉ p.original.members.map (·.former.index) ∧
    a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
    ∀ (j : Nat) row k, a.rules[j]? = some row → m.ctors[j]? = some k →
      ∃ q, before.2.ctorData k.index g.numParams row.numFields q
  ruleKeys : ∀ r ∈ p.recursors, (r.rules.map (·.ctor)).Nodup
  -- the formers, at the preceding view
  formersTyped : ∀ m ∈ (shape p w.sort).members, ∃ u, Infer src.environment 0 m.cvT.type (.sort u)
  formersSort : ∀ m ∈ (shape p w.sort).members, ∃ ds,
    m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) = some (ds, .sort w.sort)
  parameters : w.params.length = (shape p w.sort).nP
  opened : ∀ m ∈ (shape p w.sort).members, ∃ body,
    ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 = some (w.params, body)
  indices : ∀ m ∈ (shape p w.sort).members, ∃ tfvs trest,
    ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
    ∀ (k : Nat) fv, (tfvs.drop (shape p w.sort).nP)[k]? = some fv →
      ∃ u, Infer (formerView src p) ((shape p w.sort).nP + k) fv.fvarTypeD (.sort u)
  -- the constructors, at the formers' view
  ctors : ∀ m ∈ (shape p w.sort).members, ∀ c ∈ m.ctors,
    CtorCert (formerView src p) (shape p w.sort) m c.1 c.2
  -- the classes
  classRead : ConLeche.classRead (shape p w.sort).nP
    (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)) (shape p w.sort).recs
      = some w.read
  classScopes : ∀ key ∈ w.read.classes, ((ConLeche.classKeyCanon w.params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ (shape p w.sort).nP)) = true
  classCount : w.read.classes.length = w.classes.length
  classes : ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
    MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
      (ConLeche.classKeyCanon w.params key) M ∧
    PinsLiteral (ConLeche.mkFEnv src.environment) (formerView src p) (shape p w.sort).nP M
  memberClasses : (List.range (shape p w.sort).k).all
    (fun t => (w.classes.filter (·.member == some t)).length == 1) = true
  -- declared occurrence sites stay literal; copied container fields may use
  -- the separately certified normalization judgment
  rootSites : RootSites (shape p w.sort)
    ((shape p w.sort).nestCtx w.params src.environment.find?) w.holes
  -- positivity: the root frame and every outside class's seed
  root : RootCert (RawInert (formerStage before p roles) (formals p.original.numUniverses))
    (RowOK src.environment (shape p w.sort) w.gen w.read w.classes) (formerView src p) (shape p w.sort)
    ((shape p w.sort).nestCtx w.params src.environment.find?) w.params w.holes
  seeds : ∀ seed ∈ ConLeche.classSeeds ((shape p w.sort).nestCtx w.params src.environment.find?)
      w.holes w.classes,
    SeedCert (RawInert (formerStage before p roles) (formals p.original.numUniverses))
      (RowOK src.environment (shape p w.sort) w.gen w.read w.classes) (formerView src p)
      ((shape p w.sort).nestCtx w.params src.environment.find?) seed
  -- the generated recursors
  generated : pubGen (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read = some w.gen
  nestedClass : (shape p w.sort).recs.any (fun rc => !(rc.tgt < (shape p w.sort).k)) = true
  largeAllowed : (shape p w.sort).large = false ∨
    ConLeche.blockLargeElimAllowed (shape p w.sort) true = true
  agree : w.classes.map stripM = w.gen.cls.map stripM
  slots : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] →
    ∃ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read c x.cv.name = .ok (s, ihs)
  kinds : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] → x.kinds.length = x.nF
  minors : (w.read.slots.filter ConLeche.ClassSlot.isMinor).length = (w.gen.ctors.map List.length).sum
  records : (shape p w.sort).recs.length = w.read.recCls.length
  recursorsTyped : ∀ rc ∈ (shape p w.sort).recs, ∃ u, Infer (ctorView src p) 0 rc.cvR.type (.sort u)
  recursorTypes : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    (rc.tgt = (w.gen.cls.getD c default).member.getD (shape p w.sort).k ∧
      rc.rP = w.gen.nP + w.gen.slots.length ∧ rc.mI = rc.rP + (w.gen.cls.getD c default).nIdx) ∧
    ConLeche.classGenRecTy w.gen c = some rc.cvR.type
  recursorRules : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    (w.gen.ctors.getD c []).length = rc.rules.length ∧
    ∀ (j : Nat) x rule, (w.gen.ctors.getD c [])[j]? = some x → rc.rules[j]? = some rule →
      ConLeche.classGenRule w.gen (ConLeche.classRecOf w.read.recCls ((shape p w.sort).recs.map (·.cvR)))
        (rc.cvR.levelParams.map .param) c x = some rule.rhs ∧
      ∃ ty, Infer (ruleView src p) 0 rule.rhs ty
  -- the stream comparison
  recursorK : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.isK = ConLeche.recKExpected (shape p w.sort) (w.classes.getD c default)
  ruleShapes : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.rules.map (fun r => (r.ctor, r.nfields)) =
      (w.classes.getD c default).ctors.map (fun x => (x.1.name, x.2))
  majorsFire : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    ConLeche.streamNestedOk rc.cvR.type rc.mI rc.rP
      (ConLeche.generatedFire (w.classes.getD c default) rc.rP) = true
  ruleBinders : ∀ rc ∈ (shape p w.sort).recs, ∀ r ∈ rc.rules,
    ∃ rbs body, r.rhs.stripLams (rc.rP + r.nfields) = some (rbs, body) ∧
      ∀ b ∈ rbs, b.constsResolve (ctorView src p) = true
  -- projections and the installed rules' iota readings
  tables : ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables
  projections : ∀ t ∈ w.tables, ProjectionCert (ctorView src p) t
  iota : ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
    RuleParts ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
      rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc }
  -- publication
  publication : after = p.published before roles

end VLean.Core.Families.Nested.PublicCheck
