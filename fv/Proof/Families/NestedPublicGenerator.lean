import Proof.Families.NestedLiteralConstant
import ConLeche.Kernel.Inductives.GenRec
import Proof.Families.NestedLiteralRules

/-!
# A finite public generator certificate for a nested block

This is a proof-side candidate for an additional publication certificate
at the level of the parsed public stream (`BlockShape`). It is not a
premise of either admission relation. Nothing here assumes a run of the
checker or of one of its stages.

* `pubGen` computes the generator input `ClassGen` from the parsed public
  block, its canonical parameter variables, the stored environment and an
  explicit class reading `rd`. Every field is a function of that data.
  There is no existential generator. The walked constructor telescope
  `tyN` is the class's own literal specialization `tyD`.
* `PubGenCert` gates the reading against `classRead`, and the published
  recursor types and rules against `classGenRecTy` and `classGenRule` of
  `pubGen`'s output, by syntactic equality. It adds the own-class landing
  of every recursive field, the uniform shape of all classes of one outside
  family, and the self-or-refl landing across those classes.
* `classRecTysOk_of_cert` and `classRulesOk_of_cert` are the actual
  recursor-stage equations at `pureOps .verified`, at that generator, from
  literal typing and declaration guards.

The certificate is stated at the stream's names. It is invariant under an
injective renaming of constants, but that equivariance is not proved here.
The remaining joint dependency is the public walk's provenance: that the
actual `genRecCheck` builds the same `ClassGen` (its datum is the first
recorded normal form, `tyN := e0.ty`), which needs the positivity table's
entries to be literal specializations at class keys.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicGenerator
open ConLeche
open VLean.FamilySoundness.NestedLiteralInference

/-! ## The generator input, computed -/

/-- The block's canonical parameter variables, as `blockNestCtx` opens them:
the first former's leading binders at depth zero. -/
def pubParams (p : BlockShape) : Option (List Expr) := do
  let cv ← p.formers.head?
  let (fvs, _) ← openPisAtFvars p.nP cv.type 0
  pure fvs

/-- An outside former's type at a class's levels, literally (the
`familyTelescope` of a former that is not headed by a definition). -/
def pubOutsideFormer (fe : FEnv) (I : Name) (us : List Level) : Option (ConstantVal × Expr) :=
  match fe.find? I with
  | some (.indInfo cv _) =>
    if formerDefHeaded cv then none else some (cv, cv.type.instantiateLevelParams cv.levelParams us)
  | _ => none

/-- An outside class's index count, read off its literal former at its parameters. -/
def pubOutsideIdx (fe : FEnv) (I : Name) (us : List Level) (ds : List Expr) : Option Nat := do
  let (_, ty) ← pubOutsideFormer fe I us
  let inst ← instPisWith ds ty
  match inst.piBinders with
  | (ibs, .sort _) => pure ibs.length
  | _ => none

/-- **A class key, resolved without checker operations** (the pure part of
`targetMajorOf`): a member at the block's levels and parameters, or a stored
outside inductive at parameters over the block's parameters that mention a member. -/
def pubMajor (fe : FEnv) (p : BlockShape) (pfvs : List Expr) (key : ClassKey) :
    Option TargetMajor :=
  match p.memberNames.findIdx? (· == key.ind) with
  | some t => do
    let ms ← p.members[t]?
    if key.lvls == p.lps.map .param && key.ds.take p.nP == pfvs.take p.nP then
      pure { ind := key.ind, lvls := key.lvls, ds := pfvs.take p.nP, nPc := p.nP,
             nIdx := ms.nIdx, ctors := ms.ctors, member := some t, pfvs := pfvs }
    else none
  | none => do
    if key.ind == quotName then none else
    let (nPc, ctors) ← targetCtorsOf fe key.ind
    let ds := key.ds.take nPc
    if ds.length == nPc && ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) &&
        ds.any (fun x => x.nestOcc p.memberNames 0 0) then
      let nIdx ← pubOutsideIdx fe key.ind key.lvls ds
      pure { ind := key.ind, lvls := key.lvls, ds := ds, nPc := nPc, nIdx := nIdx,
             ctors := ctors, member := none, pfvs := pfvs }
    else none

/-- A class's former type (`classFormerTy`), literally. -/
def pubFormerTy (fe : FEnv) (p : BlockShape) (M : TargetMajor) : Option Expr :=
  match M.member with
  | some t => some (p.formers.getD t default).type
  | none => (pubOutsideFormer fe M.ind M.lvls).map (·.2)

/-- **A class's constructor, as the generator reads it**, with the class's
own literal specialization as both the declared and the walked telescope.
The field kinds are `classFieldsOf` on the opened specialization, with the
inductive hypotheses of the constructor's unique minor premise. -/
def pubCtor (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) : Option ClassCtor := do
  let tyD ← instPisWith M.ds (targetCtorAt M ctor.1)
  let (_, ihs) ← (classMinorSlot (m := Except CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← openPisAtFvars ctor.2 tyD (p.nP + p.k)
  let kinds ← (classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyD⟩

/-- The classes, resolved (`classKeyOf`, then `pubMajor`). -/
def pubMajors (fe : FEnv) (p : BlockShape) (params : List Expr) (rd : ClassRead) :
    Option (List TargetMajor) :=
  rd.classes.mapM fun k => do
    let key ← (classKeyOf (m := Except CheckError) p.nP params k).toOption
    pubMajor fe p params key

/-- Every class's constructors (`pubCtor`), in class order. -/
def pubCtors (p : BlockShape) (rd : ClassRead) (Ms : List TargetMajor) :
    Option (List (List ClassCtor)) :=
  (List.range Ms.length).mapM fun c =>
    (Ms.getD c default).ctors.mapM (pubCtor p rd (Ms.getD c default) c)

/-- **The public generator input.** A function of the parsed public block, its
canonical parameters, the stored environment and the class reading. -/
def pubGen (fe : FEnv) (p : BlockShape) (params : List Expr) (rd : ClassRead) :
    Option ClassGen := do
  let Ms ← pubMajors fe p params rd
  let ctors ← pubCtors p rd Ms
  let formerTys ← Ms.mapM (pubFormerTy fe p)
  let g0 : ClassGen := ⟨p.nP, params, Ms, formerTys, rd.slots, ctors,
    structElimLevel p.elim p.large, []⟩
  let pre ← g0.prefixBinders
  pure { g0 with pre := pre }

/-! ## The gate -/

/-- A recursive field's walked telescope and leaf, at the generator's datum
depth `p.nP + p.k` (`classCtorOf`). -/
def fieldLeaf (d₀ : Nat) (x : ClassCtor) (i tele : Nat) : Option (List Expr × Expr) := do
  let (fvs, _) ← openPisAtFvars x.nF x.tyN d₀
  let ws ← targetPiDomsWith fvs x.tyN
  let w ← ws[i]?
  w.stripPis tele

/-- The leaf `I.{us} D⃗ ı⃗` is at class `M`'s key. -/
def leafAtKey (M : TargetMajor) (leaf : Expr) : Bool :=
  match leaf.getAppFn with
  | .const I us => I == M.ind && us == M.lvls && leaf.getAppArgs.length == M.nPc + M.nIdx &&
      leaf.getAppArgs.take M.nPc == M.ds
  | _ => false

/-- The head constant's name of an application spine. -/
def headName (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

/-- A field kind without its landing class: what one family's classes must share. -/
def ClassField.mask : ClassField → Option Nat
  | .ordinary => none
  | .recursive _ tele => some tele

/-- **Own landing**: each recursive field of class `c`'s constructor lands,
literally, at the key of its inductive hypothesis's class. -/
def ownLandingB (g : ClassGen) (d₀ : Nat) : Bool :=
  (List.range g.cls.length).all fun c => (g.ctors.getD c []).all fun x =>
    (List.range x.kinds.length).all fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => true
      | .recursive t tele => match fieldLeaf d₀ x i tele with
        | some (_, leaf) => leafAtKey (g.cls.getD t default) leaf
        | none => false

/-- Two outside classes of one family. -/
def sameFamily (g : ClassGen) (c c' : Nat) : Bool :=
  (g.cls.getD c default).member.isNone && (g.cls.getD c' default).member.isNone &&
    (g.cls.getD c default).ind == (g.cls.getD c' default).ind

/-- **Uniform shapes**: all classes of one outside family read each
constructor with the same recursive mask, and each recursive field with
the same telescope, callee parameter count and indices after erasing
annotations. This compares every pair in the family, not only the pairs
the checker matches. It excludes blocks the checker accepts whose copies of
one container have different recursive leaf heads, such as `Layers` and
`DoubleShell` (`Shell (ShellT …)` against `ShellT`). -/
def uniformB (g : ClassGen) (d₀ : Nat) : Bool :=
  (List.range g.cls.length).all fun c => (List.range g.cls.length).all fun c' =>
    !sameFamily g c c' ||
    let xs := g.ctors.getD c []
    let xs' := g.ctors.getD c' []
    xs.length == xs'.length && (List.range xs.length).all fun j =>
      let x := xs.getD j default
      let x' := xs'.getD j default
      x.kinds.map ClassField.mask == x'.kinds.map ClassField.mask &&
      (List.range x.kinds.length).all fun i =>
        match x.kinds.getD i .ordinary, x'.kinds.getD i .ordinary with
        | .recursive t tele, .recursive t' _ =>
          -- K.53′ drops the parameters of the field's CALLEE class
          let n := (g.cls.getD t default).nPc
          n == (g.cls.getD t' default).nPc &&
          match fieldLeaf d₀ x i tele, fieldLeaf d₀ x' i tele with
          | some (tb, l), some (tb', l') =>
            tb.map Expr.eraseFVarTys == tb'.map Expr.eraseFVarTys &&
            headName l == headName l' &&
            l.getAppArgs.length == l'.getAppArgs.length &&
            (l.getAppArgs.drop n).map Expr.eraseFVarTys == (l'.getAppArgs.drop n).map Expr.eraseFVarTys
          | _, _ => false
        | _, _ => true

/-- **Self-or-refl landing** across one family: when class `c`'s datum is
read at class `c'`'s specialization, each recursive field either lands at
its own class (both self-landing, so the checker's comparison repeats the
match that selected that entry), or lands literally at the key of class
`c`'s inductive hypothesis class. -/
def selfOrReflB (g : ClassGen) (d₀ : Nat) : Bool :=
  (List.range g.cls.length).all fun c => (List.range g.cls.length).all fun c' =>
    !sameFamily g c c' ||
    let xs := g.ctors.getD c []
    let xs' := g.ctors.getD c' []
    (List.range xs.length).all fun j =>
      let x := xs.getD j default
      let x' := xs'.getD j default
      (List.range x.kinds.length).all fun i =>
        match x.kinds.getD i .ordinary, x'.kinds.getD i .ordinary with
        | .recursive t tele, .recursive t' _ => match fieldLeaf d₀ x' i tele with
          | some (_, l') => (t == c && t' == c') || leafAtKey (g.cls.getD t default) l'
          | none => false
        | _, _ => true

/-- The recursor names the generated rules call, from the stream's records
(the generated constants keep the stream's names). -/
def pubRecOf (p : BlockShape) (rd : ClassRead) : Nat → Option Name :=
  classRecOf rd.recCls (p.recs.map (·.cvR))

/-- **The public generator certificate.** Finite syntactic checks of the
parsed public block against the computed generator input `g`. -/
structure PubGenCert (fe : FEnv) (p : BlockShape) (rd : ClassRead) (g : ClassGen) : Prop where
  /-- the canonical parameters -/
  params : pubParams p = some g.params
  /-- the class reading is the trusted pre-pass's -/
  read : classRead p.nP (classNPcOf p fe) p.recs = some rd
  /-- the generator input is computed, not chosen -/
  gen : pubGen fe p g.params rd = some g
  recCount : rd.recCls.length = p.recs.length
  /-- the record's member, rule prefix and major index are the generated ones -/
  shape : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
    rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx
  /-- the published type is the generated one, syntactically -/
  types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
    classGenRecTy g c = some rc.cvR.type
  /-- the published rules are the generated ones, syntactically, in order -/
  rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
    (g.ctors.getD c []).length = rc.rules.length ∧
    ∀ (j : Nat) x rule, (g.ctors.getD c [])[j]? = some x → rc.rules[j]? = some rule →
      classGenRule g (pubRecOf p rd) (rc.cvR.levelParams.map .param) c x = some rule.rhs
  ownLanding : ownLandingB g (p.nP + p.k) = true
  uniform : uniformB g (p.nP + p.k) = true
  selfOrRefl : selfOrReflB g (p.nP + p.k) = true

/-- The generator input of a certificate is the computed one: two
certificates of one block and reading have the same generator. -/
theorem PubGenCert.gen_unique {fe : FEnv} {p : BlockShape} {rd : ClassRead} {g g' : ClassGen}
    (h : PubGenCert fe p rd g) (h' : PubGenCert fe p rd g') : g = g' := by
  have hp : g.params = g'.params := Option.some.inj (h.params.symm.trans h'.params)
  have := h.gen
  rw [hp, h'.gen] at this
  exact (Option.some.inj this).symm

/-! ## The actual recursor-stage equations -/

private theorem nodup_names {ns : List Name} (h : ns.Nodup) : Name.nodup ns = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.nodup_cons] at h
    simp [Name.nodup,h.1,ih h.2]

/-- `classConstOk` from the declaration guards and a literal typing. -/
theorem classConstOk_of_literal {env : Env} {cv : ConstantVal} {u : Level}
    (guards : ConstantSyntax env cv) (typing : LiteralInfer env 0 cv.type (.sort u)) :
    classConstOk (pureOps .verified) (mkFEnv env) cv = .ok () := by
  have inference := typing.run .verified false
  simp [classConstOk,mkFEnv_find?,guards.fresh,guards.literal,nodup_names guards.universes,
    guards.bvars,guards.fvars,guards.params,constsResolveF_eq,pureOps,inference,guards.resolves,
    mkFEnv_env,ensureSortCore_eq,whnf_sort,bind,Except.bind,pure,Except.pure]

/-- **One recursor type, accepted at the certified generator**: the generated
constant is the stream's own record. -/
theorem classRecTyOk_of_literal {env : Env} {g : ClassGen} {k : Nat} {rc : RecShape} {c : Nat}
    {u : Level}
    (shape : rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx)
    (ty : classGenRecTy g c = some rc.cvR.type)
    (guards : ConstantSyntax env rc.cvR) (typing : LiteralInfer env 0 rc.cvR.type (.sort u)) :
    classRecTyOk (pureOps .verified) (mkFEnv env) g k rc rc.cvR c = .ok rc.cvR := by
  obtain ⟨htgt, hrP, hmI⟩ := shape
  have hconst := classConstOk_of_literal guards typing
  have hdefeq : (pureOps .verified).isDefEq (mkFEnv env).env 0 rc.cvR.type rc.cvR.type = .ok true :=
    Model.isDefEqCore_self _
  rcases rc with ⟨⟨n, ls, T⟩, rP, mI, tgt, rules, isK⟩
  simp only at htgt hrP hmI ty hconst hdefeq ⊢
  simp only [classRecTyOk,htgt,hrP,hmI,ty,unwrapOr,classRecTyCheck,beq_self_eq_true,
    Bool.and_self,ite_true,pure_bind,hconst,hdefeq]
  rfl

/-- **Every recursor type, accepted at the certified generator.** -/
theorem classRecTysOk_of_literal {env : Env} {g : ClassGen} {k : Nat} :
    ∀ (rcs : List RecShape) (cs : List Nat), rcs.length = cs.length →
    (∀ (r : Nat) rc c, rcs[r]? = some rc → cs[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧
      classGenRecTy g c = some rc.cvR.type ∧ ConstantSyntax env rc.cvR ∧
      ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u)) →
    classRecTysOk (pureOps .verified) (mkFEnv env) g k rcs (rcs.map (·.cvR)) cs =
      .ok (rcs.map (·.cvR))
  | [], [], _, _ => by simp [classRecTysOk,pure,Except.pure]
  | rc :: rcs, c :: cs, hlen, h => by
    obtain ⟨hs, hty, hg, u, hu⟩ := h 0 rc c rfl rfl
    have hhead := classRecTyOk_of_literal hs hty hg hu
    have htail := classRecTysOk_of_literal (k := k) rcs cs (by simpa using hlen)
      (fun r rc' c' h1 h2 => h (r+1) rc' c' (by simpa using h1) (by simpa using h2))
    simp [classRecTysOk,hhead,htail,bind,Except.bind,pure,Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- The syntax guards of a generated rule, independently of inference. -/
structure RuleSyntax (feT feR : FEnv) (cvR : ConstantVal) (n : Nat) (gen : Expr) : Prop where
  bvars : gen.looseBVarsBounded 0 = true
  fvars : gen.hasFvar = false
  params : gen.allLevelParamsDefined cvR.levelParams = true
  resolves : gen.constsResolveF feR = true
  binders : ∃ rbs body, gen.stripLams n = some (rbs, body) ∧ ∀ b ∈ rbs, b.constsResolveF feT = true

/-- **One generated rule, accepted**, from its syntax guards and a literal typing
at the rule-less recursors' environment. -/
theorem classRuleOk_of_literal {feT feR : FEnv} {cvR : ConstantVal} {n : Nat} {gen ty : Expr}
    (guards : RuleSyntax feT feR cvR n gen) (typing : LiteralInfer feR.env 0 gen ty) :
    classRuleOk (pureOps .verified) feT feR cvR n gen = .ok gen := by
  obtain ⟨rbs, body, hstrip, hres⟩ := guards.binders
  have inference := typing.run .verified false
  simp [classRuleOk,classRuleCheck,guards.bvars,guards.fvars,guards.params,
    guards.resolves,pureOps,inference,hstrip,unwrapOr,
    bind,Except.bind,pure,Except.pure]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hres)]

/-- **A recursor's rules, accepted at the certified generator**: the installed
rules are the stream's right-hand sides. -/
theorem classRulesOk_of_literal {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name}
    {cvR : ConstantVal} {c : Nat} :
    ∀ (xs : List ClassCtor) (rules : List RecRule), xs.length = rules.length →
    (∀ (j : Nat) x rule, xs[j]? = some x → rules[j]? = some rule →
      classGenRule g recOf (cvR.levelParams.map .param) c x = some rule.rhs ∧
      RuleSyntax feT feR cvR (g.nP + g.slots.length + x.nF) rule.rhs ∧
      ∃ ty, LiteralInfer feR.env 0 rule.rhs ty) →
    classRulesOk (pureOps .verified) feT feR g recOf cvR c xs =
      .ok (rules.map (·.rhs))
  | [], [], _, _ => by simp [classRulesOk,pure,Except.pure]
  | x :: xs, rule :: rules, hlen, h => by
    obtain ⟨hgen, hsyn, ty, hty⟩ := h 0 x rule rfl rfl
    have hhead := classRuleOk_of_literal hsyn hty
    have htail := classRulesOk_of_literal (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := cvR) (c := c) xs rules (by simpa using hlen)
      (fun j x' r' h1 h2 => h (j+1) x' r' (by simpa using h1) (by simpa using h2))
    simp [classRulesOk,hgen,unwrapOr,hhead,htail,bind,Except.bind,pure,Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen


/-- **The stream's recursor constants, accepted** (`classStreamRecs`), from the
declaration guards and literal typing at the constructors' environment. -/
theorem classStreamRecs_of_literal {env : Env} :
    ∀ (rcs : List RecShape), (∀ rc ∈ rcs, ConstantSyntax env rc.cvR ∧
      ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u)) →
    classStreamRecs (pureOps .verified) (mkFEnv env) rcs = .ok (rcs.map (·.cvR))
  | [], _ => by simp [classStreamRecs,pure,Except.pure]
  | rc :: rcs, h => by
    obtain ⟨hg, u, hu⟩ := h rc List.mem_cons_self
    have hhead := checkConstantValF_of_literal hg hu
    have htail := classStreamRecs_of_literal rcs (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp [classStreamRecs,hhead,htail,bind,Except.bind,pure,Except.pure]

/-- The per-recursor rule facts at a generator: one rule per constructor of
the recursor's class, each the generated one, with its guards and a literal typing. -/
def RulesCertified (feT feR : FEnv) (g : ClassGen) (recOf : Nat → Option Name)
    (rc : RecShape) (c : Nat) : Prop :=
  (g.ctors.getD c []).length = rc.rules.length ∧
  ∀ (j : Nat) x rule, (g.ctors.getD c [])[j]? = some x → rc.rules[j]? = some rule →
    classGenRule g recOf (rc.cvR.levelParams.map .param) c x = some rule.rhs ∧
    RuleSyntax feT feR rc.cvR (g.nP + g.slots.length + x.nF) rule.rhs ∧
    ∃ ty, LiteralInfer feR.env 0 rule.rhs ty

/-- **Every recursor's rules, accepted** (`classRecsRulesOk`): the installed
family is the stream's records, each at its class, with the stream's right-hand sides. -/
theorem classRecsRulesOk_of_literal {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name} :
    ∀ (rcs : List RecShape) (cs : List Nat), rcs.length = cs.length →
    (∀ (r : Nat) rc c, rcs[r]? = some rc → cs[r]? = some c → RulesCertified feT feR g recOf rc c) →
    classRecsRulesOk (pureOps .verified) feT feR g recOf (rcs.map (·.cvR)) cs =
      .ok ((rcs.zip cs).map fun (rc, c) => (rc.cvR, g.cls.getD c default, rc.rules.map (·.rhs)))
  | [], [], _, _ => by simp [classRecsRulesOk,pure,Except.pure]
  | rc :: rcs, c :: cs, hlen, h => by
    obtain ⟨hl, hrules⟩ := h 0 rc c rfl rfl
    have hhead := classRulesOk_of_literal (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := rc.cvR) (c := c) (g.ctors.getD c []) rc.rules hl hrules
    have htail := classRecsRulesOk_of_literal (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      rcs cs (by simpa using hlen)
      (fun r rc' c' h1 h2 => h (r+1) rc' c' (by simpa using h1) (by simpa using h2))
    simp only [classRecsRulesOk,hhead,htail,bind,Except.bind,pure,Except.pure,List.map_cons,
      List.zip_cons_cons]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- **The generated stage's tail, at a certified generator** (the last three steps of
`genRecCheck`, after the generator input is built): the stream's recursor constants, the
generated types against them, and the generated rules at the rule-less recursors'
environment. The output is the stream's own family. No checker run is assumed. -/
theorem genStageTail_of_literal {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    (hlen : p.recs.length = rd.recCls.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      RulesCertified (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    (do
      let cvRis ← classStreamRecs (pureOps .verified) (mkFEnv env) p.recs
      let cvGs ← classRecTysOk (pureOps .verified) (mkFEnv env) g p.k p.recs cvRis rd.recCls
      classRecsRulesOk (pureOps .verified) (mkFEnv env)
        (classFeR p g.cls cvGs rd.recCls (mkFEnv env)) g (classRecOf rd.recCls cvGs) cvGs rd.recCls) =
      .ok ((p.recs.zip rd.recCls).map fun (rc, c) =>
        (rc.cvR, g.cls.getD c default, rc.rules.map (·.rhs))) := by
  have h1 := classStreamRecs_of_literal p.recs consts
  have h2 := classRecTysOk_of_literal (k := p.k) (g := g) p.recs rd.recCls hlen
    (fun r rc c hr hc => by
      obtain ⟨hs, ht⟩ := types r rc c hr hc
      obtain ⟨hg, u, hu⟩ := consts rc (List.mem_of_getElem? hr)
      exact ⟨hs, ht, hg, u, hu⟩)
  have h3 := classRecsRulesOk_of_literal p.recs rd.recCls hlen rules
  simp only [h1,h2,bind,Except.bind]
  exact h3

/-- The rule callees depend only on the recursor names: the generated
constants keep the stream's names. -/
theorem classRecOf_names (recCls : List Nat) (cvs cvs' : List ConstantVal)
    (h : cvs.map (·.name) = cvs'.map (·.name)) (t : Nat) :
    classRecOf recCls cvs t = classRecOf recCls cvs' t := by
  have hl : cvs.length = cvs'.length := by simpa using congrArg List.length h
  unfold classRecOf
  rw [hl]
  cases (List.range cvs'.length).find? (fun r => recCls.getD r 0 == t) with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    congr 1
    have := congrArg (fun l => l[r]?) h
    simp only [List.getElem?_map] at this
    simp only [List.getD_eq_getElem?_getD]
    cases h1 : cvs[r]? <;> cases h2 : cvs'[r]? <;> simp_all

end VLean.FamilySoundness.NestedPublicGenerator
