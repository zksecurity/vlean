import Proof.Families.NestedRelaxedGeometry
import Proof.Families.NestedRelaxedClasses
import Proof.Families.NestedPublicTailCertificate
import Proof.Families.NestedPublicIotaCertificate
import Proof.Families.NestedPublicRootProducer
import Proof.Families.NestedPublicRowCertificate

/-!
# The relaxed certificate's stage gates over a witness

For a witness `w`, each field of `RelaxedCertificate` that reads a stage bundle is decided by the
finite producers of the stage certificates, with soundness to the field's exact statement:

* `formersTypedB`, `indicesB`, `ctorsB`, `classesB`, `streamTypedB` (the formers' and constructors'
  stage),
* `rootB`, `seedsB`: the finite root and seed producers, their rows gated by `rowsSelectB` at the
  constructors' row bundle (so the rows satisfy `RelaxedRows`),
* the generated types and rules, the stream types and rules, the projections and the iota readings.

`GateCfg` fixes the literal slots (only validated ones), the producers' fuels and the walk's gas. The
soundness theorems take the positive source facts as hypotheses (`Support`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedGate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedPublicInferCertificate
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicTailCertificate VLean.FamilySoundness.NestedPublicIotaCertificate
  VLean.FamilySoundness.NestedPublicWalkProducer VLean.FamilySoundness.NestedPublicRootProducer
  VLean.FamilySoundness.NestedRelaxedClasses VLean.FamilySoundness.NestedPublicRowCertificate
  VLean.FamilySoundness.NestedPublicCompareCertificate

structure GateCfg where
  natSlot : Option Nat
  strSlot : Option Nat
  nfuel : Nat
  ifuel : Nat
  wfuel : Nat
  tfuel : Nat
  afuel : Nat
  gas : Nat
  mfuel : Nat
  siteFuel : Nat
  iotaFuel : Nat

/-- The positive facts the soundness of the stage gates reads. -/
structure Entries (source : Environment) (G : GateCfg) : Prop where
  nat : ∀ s, G.natSlot = some s → ∃ x : NatEntry source, x.slot = s
  str : ∀ s, G.strSlot = some s → ∃ x : StringEntry source, x.slot = s

section Gates
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
  (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg)

def sortB (b : StageBundle) (d : Nat) (e : ConLeche.Expr) : Bool :=
  match inferAtTypeG G.natSlot G.strSlot b.stage b.view b.formals G.nfuel G.ifuel d e with
  | some (.sort _) => true
  | _ => false

theorem sortB_sound {source : Environment} (E : Entries source G) {b : StageBundle}
    (heads : HeadSupport b.stage b.view) {d : Nat} {e : ConLeche.Expr} (h : sortB G b d e = true) :
    ∃ u, b.infer source d e (.sort u) := by
  unfold sortB at h
  cases hq : inferAtTypeG G.natSlot G.strSlot b.stage b.view b.formals G.nfuel G.ifuel d e with
  | none => simp [hq] at h
  | some ty =>
    cases ty <;> simp only [hq] at h <;> try (simp at h; done)
    case sort u => exact ⟨u, inferAtTypeG_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.ifuel d e _ hq⟩

/-! ## The formers and constructors -/

def formersTypedB : Bool :=
  (shape p w.sort).members.all fun m => sortB G (beforeBundle src p) 0 m.cvT.type

theorem formersTypedB_sound {source : Environment} (E : Entries source G)
    (heads : HeadSupport (beforeBundle src p).stage (beforeBundle src p).view)
    (h : formersTypedB p src w G = true) :
    ∀ m ∈ (shape p w.sort).members, ∃ u, (beforeBundle src p).infer source 0 m.cvT.type (.sort u) :=
  fun m hm => sortB_sound G E heads (List.all_eq_true.mp h m hm)

def indicesB : Bool :=
  (shape p w.sort).members.all fun m =>
    match ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 with
    | some (tfvs, _) => (tfvs.drop (shape p w.sort).nP).zipIdx.all fun (fv, k) =>
        sortB G (formerBundle roles src p) ((shape p w.sort).nP + k) fv.fvarTypeD
    | none => false

theorem indicesB_sound {source : Environment} (E : Entries source G)
    (heads : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (h : indicesB roles p src w G = true) :
    ∀ m ∈ (shape p w.sort).members, ∃ tfvs trest,
      ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      ∀ (k : Nat) fv, (tfvs.drop (shape p w.sort).nP)[k]? = some fv →
        ∃ u, (formerBundle roles src p).infer source ((shape p w.sort).nP + k) fv.fvarTypeD (.sort u) := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  cases ho : ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 with
  | none => simp [ho] at this
  | some q =>
    obtain ⟨tfvs, trest⟩ := q
    simp only [ho] at this
    refine ⟨tfvs, trest, rfl, fun k fv hk => ?_⟩
    have mem : (fv, k) ∈ (tfvs.drop (shape p w.sort).nP).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hk
    exact sortB_sound G E heads (List.all_eq_true.mp this (fv, k) mem)

def ctorsB : Bool :=
  (shape p w.sort).members.all fun m => m.ctors.all fun c =>
    ctorAtB G.natSlot G.strSlot (formerBundle roles src p) G.nfuel G.ifuel (shape p w.sort) m c.1 c.2

theorem ctorsB_sound {source : Environment} (E : Entries source G)
    (heads : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (h : ctorsB roles p src w G = true) :
    ∀ m ∈ (shape p w.sort).members, ∀ c ∈ m.ctors,
      CtorCertAt source (formerBundle roles src p) (shape p w.sort) m c.1 c.2 :=
  fun m hm c hc => ctorAtB_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.ifuel
    (List.all_eq_true.mp (List.all_eq_true.mp h m hm) c hc)

def streamTypedB : Bool :=
  (shape p w.sort).recs.all fun rc => sortB G (ctorRecBundle roles src p) 0 rc.cvR.type

theorem streamTypedB_sound {source : Environment} (E : Entries source G)
    (heads : HeadSupport (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view)
    (h : streamTypedB roles p src w G = true) :
    ∀ rc ∈ (shape p w.sort).recs, ∃ u, (ctorRecBundle roles src p).infer source 0 rc.cvR.type (.sort u) :=
  fun rc hrc => sortB_sound G E heads (List.all_eq_true.mp h rc hrc)

/-! ## The classes -/

def classesB : Bool :=
  w.read.classes.zipIdx.all fun (key, i) =>
    match w.classes[i]? with
    | some M =>
      majorLitB (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
          (ConLeche.classKeyCanon w.params key) M &&
        pinsAtB G.natSlot G.strSlot (formerBundle roles src p) G.nfuel G.ifuel
          (ConLeche.mkFEnv src.environment) (shape p w.sort).nP M
    | none => false

theorem classesB_sound {source : Environment} (E : Entries source G)
    (heads : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (h : classesB roles p src w G = true) :
    ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
      MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
        (ConLeche.classKeyCanon w.params key) M ∧
      PinsAt source (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
        (shape p w.sort).nP M := by
  intro i key M hk hM
  have mem : (key, i) ∈ w.read.classes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hk
  have := List.all_eq_true.mp h (key, i) mem
  simp only [hM, Bool.and_eq_true] at this
  exact ⟨majorLitB_sound this.1, pinsAtB_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.ifuel this.2⟩

/-! ## The root, the seeds and the row gate -/

def rootSitesB : Bool :=
  let sh := shape p w.sort
  let ctx := sh.nestCtx w.params src.environment.find?
  let levels := ctx.lps.map ConLeche.Level.param
  let hi := ctx.hiAt 0
  sh.memberCtors.all fun cs => cs.all fun ctor =>
    match ConLeche.nestCrest ctx.names levels ctx.params w.holes
        (ctor.1.type.instantiateLevelParams ctor.1.levelParams levels) with
    | some crest =>
      match ConLeche.openPisAtFvars ctor.2 crest hi with
      | some (fields, _) => fields.zipIdx.all fun (f, i) =>
          literalSite ctx G.siteFuel (hi + i) f.fvarTypeD
      | none => false
    | none => false

theorem rootSitesB_sound (h : rootSitesB p src w G = true) :
    RootSites (shape p w.sort) (relaxedCtx src p w) w.holes := by
  change ((shape p w.sort).memberCtors.all fun cs => cs.all fun ctor =>
    match ConLeche.nestCrest (relaxedCtx src p w).names ((relaxedCtx src p w).lps.map .param)
        (relaxedCtx src p w).params w.holes
        (ctor.1.type.instantiateLevelParams ctor.1.levelParams ((relaxedCtx src p w).lps.map .param)) with
    | some crest =>
      match ConLeche.openPisAtFvars ctor.2 crest ((relaxedCtx src p w).hiAt 0) with
      | some (fields, _) => fields.zipIdx.all fun (f, i) =>
          literalSite (relaxedCtx src p w) G.siteFuel ((relaxedCtx src p w).hiAt 0 + i) f.fvarTypeD
      | none => false
    | none => false) = true at h
  intro cs hcs ctor hct
  have := List.all_eq_true.mp (List.all_eq_true.mp h cs hcs) ctor hct
  cases hc : ConLeche.nestCrest (relaxedCtx src p w).names ((relaxedCtx src p w).lps.map .param)
      (relaxedCtx src p w).params w.holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams ((relaxedCtx src p w).lps.map .param)) with
  | none => simp [hc] at this
  | some crest =>
    simp only [hc] at this
    cases ho : ConLeche.openPisAtFvars ctor.2 crest ((relaxedCtx src p w).hiAt 0) with
    | none => simp [ho] at this
    | some q =>
      obtain ⟨fields, rest⟩ := q
      simp only [ho] at this
      refine ⟨crest, fields, rest, G.siteFuel, rfl, ho, fun i field hf => ?_⟩
      have mem : (field, i) ∈ fields.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hf
      exact List.all_eq_true.mp this (field, i) mem

def walkCfg : Cfg :=
  ⟨G.natSlot, G.strSlot, (formerBundle roles src p).stage, (formerBundle roles src p).view,
    (formerBundle roles src p).formals, G.nfuel, G.ifuel, G.wfuel, relaxedCtx src p w⟩

/-- The rows' gate: every returned row is selected at the constructors' row bundle. -/
def rowsGateB (rows : List ConLeche.NestCtorNf) : Bool :=
  rowsSelectB G.natSlot G.strSlot (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view
    (ctorRowBundle roles src p).formals G.nfuel G.tfuel G.afuel (shape p w.sort) w.gen w.read w.classes rows

theorem rowsGateB_sound (E : Entries before.1 G)
    (heads : HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view)
    {rows : List ConLeche.NestCtorNf} (h : rowsGateB roles p src w G rows = true) :
    ∀ e ∈ rows, RelaxedRows roles src p w e :=
  rowsSelectB_sound G.natSlot G.strSlot _ _ _ G.nfuel G.tfuel G.afuel _ E.nat E.str heads h

def nselOf (sh : ConLeche.BlockShape) (params holes : List ConLeche.Expr)
    (cs : List (ConLeche.ConstantVal × Nat)) : Nat :=
  (cs.filterMap fun x =>
    (ConLeche.nestCrest sh.memberNames (sh.lps.map .param) params holes
      (x.1.type.instantiateLevelParams x.1.levelParams (sh.lps.map .param))).map ConLeche.whnfWalkFuel).foldl
    min ConLeche.fuelSlack

def seedFuelOf (s : ConLeche.NestKey × Nat) : Nat :=
  s.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack

def rootB : Bool :=
  match rootCertB (walkCfg roles p src w G) G.gas G.mfuel (nselOf (shape p w.sort) w.params w.holes)
      (shape p w.sort) w.params w.holes with
  | some rows => rowsGateB roles p src w G rows
  | none => false

theorem rootB_sound (E : Entries before.1 G)
    (headsF : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (headsR : HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view)
    (h : rootB roles p src w G = true) :
    RootCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
      (formerBundle roles src p).view (RelaxedRows roles src p w) (shape p w.sort)
      (relaxedCtx src p w) w.params w.holes := by
  unfold rootB at h
  cases hr : rootCertB (walkCfg roles p src w G) G.gas G.mfuel (nselOf (shape p w.sort) w.params w.holes)
      (shape p w.sort) w.params w.holes with
  | none => simp [hr] at h
  | some rows =>
    simp only [hr] at h
    exact rootCertB_sound (walkCfg roles p src w G) E.nat E.str headsF (RelaxedRows roles src p w) hr
      (rowsGateB_sound roles p src w G E headsR h)

def seedsB : Bool :=
  (ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes).all fun s =>
    match seedB (walkCfg roles p src w G) G.gas (seedFuelOf s) s with
    | some rows => rowsGateB roles p src w G rows
    | none => false

theorem seedsB_sound (E : Entries before.1 G)
    (headsF : HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view)
    (headsR : HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view)
    (h : seedsB roles p src w G = true) :
    ∀ seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes,
      SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
        (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) seed := by
  intro seed hs
  have := List.all_eq_true.mp h seed hs
  cases hr : seedB (walkCfg roles p src w G) G.gas (seedFuelOf seed) seed with
  | none => simp [hr] at this
  | some rows =>
    simp only [hr] at this
    exact seedB_sound (walkCfg roles p src w G) E.nat E.str headsF (RelaxedRows roles src p w) hr
      (rowsGateB_sound roles p src w G E headsR this)

/-! ## The generated family and the stream -/

def generatedTypesB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.read.recCls[r]?, w.gtys[r]? with
    | some c, some t =>
      rc.tgt == (w.gen.cls.getD c default).member.getD (shape p w.sort).k &&
      rc.rP == w.gen.nP + w.gen.slots.length &&
      rc.mI == rc.rP + (w.gen.cls.getD c default).nIdx &&
      (match ConLeche.classGenRecTy w.gen c with | some t' => t' == t | none => false) &&
      t.looseBVarsBounded 0 && !t.hasFvar && t.allLevelParamsDefined rc.cvR.levelParams &&
      sortB G (ctorRecBundle roles src p) 0 t &&
      compareAtB (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view
        (ctorRecBundle roles src p).formals 0 rc.cvR.type t
    | _, _ => false

theorem generatedTypesB_sound (E : Entries before.1 G)
    (heads : HeadSupport (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view)
    (h : generatedTypesB roles p src w G = true) :
    ∀ (r : Nat) rc c t, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
      w.gtys[r]? = some t →
      (rc.tgt = (w.gen.cls.getD c default).member.getD (shape p w.sort).k ∧
        rc.rP = w.gen.nP + w.gen.slots.length ∧ rc.mI = rc.rP + (w.gen.cls.getD c default).nIdx) ∧
      ConLeche.classGenRecTy w.gen c = some t ∧
      t.looseBVarsBounded 0 = true ∧ t.hasFvar = false ∧
      t.allLevelParamsDefined rc.cvR.levelParams = true ∧
      (∃ u, (ctorRecBundle roles src p).infer before.1 0 t (.sort u)) ∧
      (ctorRecBundle roles src p).compare 0 rc.cvR.type t := by
  intro r rc c t hrc hc ht
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrc
  have := List.all_eq_true.mp h (rc, r) mem
  simp only [hc, ht, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := this
  cases hg : ConLeche.classGenRecTy w.gen c with
  | none => simp [hg] at c4
  | some t' =>
    simp only [hg, beq_iff_eq] at c4
    subst c4
    exact ⟨⟨c1, c2, c3⟩, rfl, c5, c6, c7, sortB_sound G E heads c8, compareAtB_sound heads c9⟩

def generatedRulesB : Bool :=
  let sh := shape p w.sort
  let recOf := ConLeche.classRecOf w.read.recCls (generatedConsts sh.recs w.gtys)
  let ctorV := ctorView src p
  let b := rulesBundle roles src p w
  sh.recs.zipIdx.all fun (rc, r) =>
    match w.read.recCls[r]?, w.gens[r]? with
    | some c, some gens =>
      (w.gen.ctors.getD c []).length == gens.length &&
      (w.gen.ctors.getD c []).zipIdx.all fun (x, j) =>
        match gens[j]? with
        | some g =>
          (ConLeche.classGenRule w.gen recOf
              (rc.cvR.levelParams.map .param) c x == some g) &&
          g.looseBVarsBounded 0 && !g.hasFvar && g.allLevelParamsDefined rc.cvR.levelParams &&
          (match g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) with
            | some (rbs, _) => rbs.all (resolvesAtB G.natSlot G.strSlot ctorV)
            | none => false) &&
          (inferAtTypeG G.natSlot G.strSlot b.stage b.view b.formals G.nfuel G.ifuel 0 g).isSome
        | none => false
    | _, _ => false

theorem generatedRulesB_sound (E : Entries before.1 G)
    (heads : HeadSupport (rulesBundle roles src p w).stage (rulesBundle roles src p w).view)
    (h : generatedRulesB roles p src w G = true) :
    ∀ (r : Nat) rc c gens, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
      w.gens[r]? = some gens →
      (w.gen.ctors.getD c []).length = gens.length ∧
      ∀ (j : Nat) x g, (w.gen.ctors.getD c [])[j]? = some x → gens[j]? = some g →
        ConLeche.classGenRule w.gen
            (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
            (rc.cvR.levelParams.map .param) c x = some g ∧
        g.looseBVarsBounded 0 = true ∧ g.hasFvar = false ∧
        g.allLevelParamsDefined rc.cvR.levelParams = true ∧
        (∃ rbs body, g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) = some (rbs, body) ∧
          ∀ b ∈ rbs, ResolvesAt before.1 (ctorView src p) b) ∧
        ∃ ty, (rulesBundle roles src p w).infer before.1 0 g ty := by
  intro r rc c gens hrc hc hg
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrc
  have := List.all_eq_true.mp h (rc, r) mem
  simp only [hc, hg, Bool.and_eq_true, beq_iff_eq] at this
  refine ⟨this.1, fun j x g hx hgj => ?_⟩
  have memx : (x, j) ∈ (w.gen.ctors.getD c []).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hx
  have h2 := List.all_eq_true.mp this.2 (x, j) memx
  simp only [hgj, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := h2
  refine ⟨e1, e2, e3, e4, ?_, ?_⟩
  · cases hs : g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) with
    | none => simp [hs] at e5
    | some q =>
      obtain ⟨rbs, body⟩ := q
      simp only [hs] at e5
      exact ⟨rbs, body, rfl, fun b hb => resolvesAtB_sound G.natSlot G.strSlot E.nat E.str _ b
        (List.all_eq_true.mp e5 b hb)⟩
  · cases hi : inferAtTypeG G.natSlot G.strSlot (rulesBundle roles src p w).stage (rulesBundle roles src p w).view
        (rulesBundle roles src p w).formals G.nfuel G.ifuel 0 g with
    | none => simp [hi] at e6
    | some ty => exact ⟨ty, inferAtTypeG_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.ifuel 0 g ty hi⟩

def streamTypesB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.gtys[r]? with
    | some t => rc.cvR.type == t ||
        recTypeAtB G.natSlot G.strSlot (streamBundle roles src p w) G.nfuel G.tfuel rc.cvR.levelParams
          (rc.mI + 1) rc.cvR.type t
    | none => false

theorem streamTypesB_sound (E : Entries before.1 G)
    (heads : HeadSupport (streamBundle roles src p w).stage (streamBundle roles src p w).view)
    (h : streamTypesB roles p src w G = true) :
    ∀ (r : Nat) rc t, (shape p w.sort).recs[r]? = some rc → w.gtys[r]? = some t →
      rc.cvR.type = t ∨
        RecTypeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams (rc.mI + 1) rc.cvR.type t := by
  intro r rc t hrc ht
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrc
  have := List.all_eq_true.mp h (rc, r) mem
  simp only [ht, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with e | e
  · exact .inl e
  · exact .inr (recTypeAtB_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.tfuel e)

def streamRulesB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.gens[r]? with
    | some gens => rc.rules.length == gens.length && rc.rules.zipIdx.all fun (rule, j) =>
        match gens[j]? with
        | some g => rule.rhs == g ||
            ruleAgreeAtB G.natSlot G.strSlot (streamBundle roles src p w) G.nfuel G.tfuel rc.cvR.levelParams rule.rhs g
        | none => false
    | none => false

theorem streamRulesB_sound (E : Entries before.1 G)
    (heads : HeadSupport (streamBundle roles src p w).stage (streamBundle roles src p w).view)
    (h : streamRulesB roles p src w G = true) :
    ∀ (r : Nat) rc gens, (shape p w.sort).recs[r]? = some rc → w.gens[r]? = some gens →
      rc.rules.length = gens.length ∧
      ∀ (j : Nat) rule g, rc.rules[j]? = some rule → gens[j]? = some g →
        rule.rhs = g ∨ RuleAgreeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams rule.rhs g := by
  intro r rc gens hrc hg
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrc
  have := List.all_eq_true.mp h (rc, r) mem
  simp only [hg, Bool.and_eq_true, beq_iff_eq] at this
  refine ⟨this.1, fun j rule g hr hgj => ?_⟩
  have memr : (rule, j) ∈ rc.rules.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hr
  have h2 := List.all_eq_true.mp this.2 (rule, j) memr
  simp only [hgj, Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with e | e
  · exact .inl e
  · exact .inr (ruleAgreeAtB_sound G.natSlot G.strSlot E.nat E.str heads G.nfuel G.tfuel e)

def projectionsB : Bool := w.tables.all (projectionAtB G.natSlot G.strSlot (ctorView src p))

theorem projectionsB_sound (E : Entries before.1 G) (h : projectionsB p src w G = true) :
    ∀ t ∈ w.tables, ProjectionAt before.1 (ctorView src p) t :=
  fun t ht => projectionAtB_sound G.natSlot G.strSlot E.nat E.str (List.all_eq_true.mp h t ht)

variable (annotations : Nat → Option Nat)

def iotaB : Bool :=
  (shape p w.sort).recs.all fun rc => rc.rules.zipIdx.all fun (rl, i) =>
    rulePartsAtB annotations G.iotaFuel
      ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
      rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc }

theorem iotaB_sound (h : iotaB p src w G annotations = true) :
    ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsAt annotations
        ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
        rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc } := by
  intro rc hrc i rl hi
  have mem : (rl, i) ∈ rc.rules.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  exact rulePartsAtB_sound (List.all_eq_true.mp (List.all_eq_true.mp h rc hrc) (rl, i) mem)

end Gates

end VLean.FamilySoundness.NestedRelaxedGate
