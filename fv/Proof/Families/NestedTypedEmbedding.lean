import Proof.Families.NestedTypedBlock
import Proof.Families.NestedTermComparison
import Proof.Families.NestedLiteralRules

/-!
# The strict certificates embed into the typed ones

Every strict certificate (`LiteralWalkP`, `RootCert`, `SeedCert`, `PassCertSel`, `BlockCertSel`) is a
typed certificate at any typing judgment `Ty` that contains the literal one, any normalization `NF`
that contains the reflexive weak-head normal forms, and any comparison `cmp` that is reflexive: the
leaf judgments embed one by one and the finite shape is unchanged (the family keys are `SpineBy`
with reflexive comparison). `embedTerm` instantiates this at `TermInfer termCmp`, `HeadNormal` and
`termCmp`, the judgments the finite producers build, so the relaxed architecture's certificates
include the strict ones.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedEmbedding
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTypedPass VLean.FamilySoundness.NestedTypedGenRec
  VLean.FamilySoundness.NestedTypedBlock
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralKeys VLean.Families.NestedLiteralWhnf
  VLean.FamilySoundness.NestedLiteralInference

section Generic
variable {Ty : Typing} {NF : Normalization} {cmp : Cmp}

/-- The three leaf embeddings. -/
structure Embeds (Ty : Typing) (NF : Normalization) (cmp : Cmp) : Prop where
  ty : ∀ env d e ty, LiteralInfer env d e ty → Ty env d e ty
  nf : ∀ env d e, WalkWhnf env e → NF env d e e
  refl : ∀ env d x, cmp env d x x

theorem SpineTyped.toBy (emb : Embeds Ty NF cmp) {env : Env} {d : Nat} {t : ConLeche.Expr}
    {ds : List ConLeche.Expr} (h : SpineTyped env d t ds) : SpineBy Ty cmp env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a as arg rest ih => exact .cons ty body a ty as (emb.ty _ _ _ _ arg) (emb.refl _ _ _) ih

theorem FamilyKeyLit.toTypedG (emb : Embeds Ty NF cmp) {ctx : NestCtx} {env : Env} {d : Nat} {c : Name}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} (h : FamilyKeyLit ctx env d c us ds) :
    FamilyKeyTyped Ty cmp ctx env d c us ds := by
  obtain ⟨cv, caps, found, arity, shows, spine⟩ := h
  exact ⟨cv, caps, found, arity, shows, SpineTyped.toBy emb spine⟩

/-- **A strict walk is a typed walk.** -/
theorem LiteralWalkP.toTypedG (emb : Embeds Ty NF cmp) {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    {n : Nat} {J : PosJR} (h : LiteralWalkP P env ctx n J) :
    TypedWalk Ty NF (FamilyKeyTyped Ty cmp) P env ctx n J := by
  induction h with
  | @const n act prog dep kb e hlit hocc =>
    have := TypedWalk.const (Ty := Ty) (NF := NF) (KT := FamilyKeyTyped Ty cmp) (P := P) (env := env)
      (ctx := ctx) (n := n) (act := act) (prog := prog) (dep := dep) (kb := kb) (e := e) (w := e)
      (emb.nf _ _ _ hlit) hocc
    simpa using this
  | @pi n m act prog dep kb a b k nb hocc ha hm hb ih =>
    exact .pi (emb.nf _ _ _ (.inl (.forallE a b))) hocc ha hm ih
  | hole hlit hocc hfn hlo hhi hlen hfree =>
    exact .hole (emb.nf _ _ _ hlit) hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har =>
    exact .frameHole (emb.nf _ _ _ hlit) hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm hfr ih =>
    exact .cont (emb.nf _ _ _ (.inl hlit)) hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm ih
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ih =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors
      (fun p hp => FamilyKeyLit.toTypedG emb (hkty p hp)) hm ih
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hinfer hrow hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    exact .ctorsCons hnd hcrest (emb.ty _ _ _ _ hinfer) hrow hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ ha hm₃ hb iha ihb => exact .teleCons hm₁ iha hm₃ ihb

/-! ### The root and the seeds -/

theorem AbsCtorLiteral.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {ctx : NestCtx}
    {c : ConstantVal × Nat} {nf : ConLeche.Expr}
    (h : VLean.Families.NestedLiteralRoot.AbsCtorLiteral env ctx c nf) : AbsCtorTyped Ty env ctx c nf := by
  obtain ⟨hdef, xs, rest, hop, hf⟩ := h
  exact ⟨hdef, xs, rest, hop, FieldsLiteral.toTyped emb.ty hf⟩

theorem RootTele.toTypedG (emb : Embeds Ty NF cmp) {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    {holes : List ConLeche.Expr} {ctor : ConstantVal × Nat}
    (h : VLean.Families.NestedLiteralRoot.RootTele P env ctx holes ctor) :
    RootTeleTyped Ty NF (FamilyKeyTyped Ty cmp) P env ctx holes ctor := by
  obtain ⟨crest, m, ks, nds, cur, hc, hw, hab⟩ := h
  exact ⟨crest, m, ks, nds, cur, hc, LiteralWalkP.toTypedG emb hw, AbsCtorLiteral.toTypedG emb hab⟩

theorem RootCert.toTypedG (emb : Embeds Ty NF cmp) {P : NestCtorNf → Prop} {env : Env} {p : BlockShape}
    {params holes : List ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralPass.RootCert P env p params holes) :
    RootCertTyped Ty NF (FamilyKeyTyped Ty cmp) P env p params holes where
  head := h.head
  holesRead := h.holesRead
  uniform := h.uniform
  walk := fun cs hcs => by
    obtain ⟨n, hn, hw⟩ := h.walk cs hcs
    exact ⟨n, hn, LiteralWalkP.toTypedG emb hw⟩
  fields := fun cs hcs ctor hctor => RootTele.toTypedG emb (h.fields cs hcs ctor hctor)

theorem SeedCert.toTypedG (emb : Embeds Ty NF cmp) {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    {s : NestKey × Nat} (h : VLean.Families.NestedLiteralSeeds.SeedCert P env ctx s) :
    SeedCertTyped Ty NF (FamilyKeyTyped Ty cmp) P env ctx s := by
  obtain ⟨nI, cty, n, grp, hnI, hl, hw, hh, hn⟩ := h
  exact ⟨nI, cty, n, grp, hnI, hl, LiteralWalkP.toTypedG emb hw, hh, hn⟩

/-! ### The first pass and the block -/

theorem PinsLiteral.toTypedG (emb : Embeds Ty NF cmp) {fe : FEnv} {d : Nat} {M : TargetMajor}
    (h : VLean.FamilySoundness.NestedLiteralMajors.PinsLiteral fe d M) : PinsTyped Ty cmp fe d M := by
  intro hm
  obtain ⟨args, cv, caps, stored, arity, literal, spine⟩ := h hm
  exact ⟨fun a ha => let ⟨ty, hty⟩ := args a ha; ⟨ty, emb.ty _ _ _ _ hty⟩, cv, caps, stored, arity,
    literal, SpineTyped.toBy emb spine⟩

theorem ClassesCert.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {p : BlockShape}
    {params : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    (h : VLean.FamilySoundness.NestedLiteralPass.ClassesCert env p params rd Ms) :
    ClassesCertTyped Ty cmp env p params rd Ms :=
  ⟨h.read, h.scopeKeys,
    pairs_mono (fun _ _ hh => ⟨hh.1, PinsLiteral.toTypedG emb hh.2⟩) h.majors, h.members⟩

theorem FormerCert.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params : List ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralPass.FormerCert env p s params) :
    FormerCertTyped Ty env p s params :=
  ⟨h.nonempty, h.guards,
    fun m hm => let ⟨u, hu⟩ := h.typed m hm; ⟨u, emb.ty _ _ _ _ hu⟩,
    h.telescopes, h.parameters, h.opened⟩

theorem IndicesLiteral.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {nP : Nat} {fvs : List ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralCtors.IndicesLiteral env nP fvs) : IndicesTyped Ty env nP fvs :=
  fun k fv hk => let ⟨u, hu⟩ := h k fv hk; ⟨u, emb.ty _ _ _ _ hu⟩

theorem RulesCertified.toTypedG (emb : Embeds Ty NF cmp) {feT feR : FEnv} {g : ClassGen}
    {recOf : Nat → Option Name} {rc : RecShape} {c : Nat}
    (h : VLean.FamilySoundness.NestedPublicGenerator.RulesCertified feT feR g recOf rc c) :
    VLean.FamilySoundness.NestedTypedGenerator.TypedRulesCertified Ty feT feR g recOf rc c :=
  ⟨h.1, fun j x rule hx hr =>
    let ⟨a, b, ty, hty⟩ := h.2 j x rule hx hr
    ⟨a, b, ty, emb.ty _ _ _ _ hty⟩⟩

theorem GenCert.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (h : VLean.FamilySoundness.NestedLiteralBlock.GenCert env p s params rd Ms g) :
    GenCertTyped Ty env p s params rd Ms g :=
  ⟨h.gen, h.nested, h.large, h.classes, h.slot, h.kinds, h.minors, h.records,
    fun rc hrc => let ⟨a, u, hu⟩ := h.consts rc hrc; ⟨a, u, emb.ty _ _ _ _ hu⟩, h.types,
    fun r rc c h1 h2 => RulesCertified.toTypedG emb (h.rules r rc c h1 h2)⟩

theorem PassCertSel.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (h : VLean.FamilySoundness.NestedSelectedBlock.PassCertSel env p s params holes rd Ms g) :
    PassCertTyped Ty NF cmp env p s params holes rd Ms g where
  formers := FormerCert.toTypedG emb h.formers
  ctors := fun m hm c hc => CtorLiteral.toTyped emb.ty (h.ctors m hm c hc)
  classes := ClassesCert.toTypedG emb h.classes
  root := RootCert.toTypedG emb h.root
  seeds := fun seed hs => SeedCert.toTypedG emb (h.seeds seed hs)

/-- **The strict public block certificate at the selection gate is a typed one.** -/
theorem BlockCertSel.toTypedG (emb : Embeds Ty NF cmp) {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (h : VLean.FamilySoundness.NestedSelectedBlock.BlockCertSel env block np p s params holes rd Ms g Q) :
    BlockCertTyped Ty NF cmp env block np p s params holes rd Ms g Q where
  nodup := h.nodup
  bools := h.bools
  pass := PassCertSel.toTypedG emb h.pass
  indices := fun m hm => let ⟨a, b, hop, hi⟩ := h.indices m hm; ⟨a, b, hop, IndicesLiteral.toTypedG emb hi⟩
  generator := GenCert.toTypedG emb h.generator
  stream := h.stream
  tables := h.tables
  projections := h.projections
  params := h.params
  names := h.names
  iota := h.iota

end Generic

/-! ## The term judgments -/

section Term
open VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedTermComparison
  VLean.FamilySoundness.NestedHeadReduction

/-- The head normalization of the finite producers, as a normalization judgment (the depth is
ignored). -/
def headNf : Normalization := fun env _ e nf => HeadNormal env e nf

theorem headNf_run : NormalizationRun headNf :=
  fun env d e nf h => h.run .verified false d

/-- The finite typing judgment. -/
abbrev termTy : Typing := TermInfer termCmp

/-- **The strict leaf judgments embed into the term judgments.** -/
theorem embedTerm : Embeds termTy headNf termCmp where
  ty := fun _ _ _ _ h => TermInfer.ofLiteral termCmp_refl h
  nf := fun _ _ e h => ⟨.refl e, h⟩
  refl := termCmp_refl

/-- **A strict block certificate at the selection gate is a typed one at the term judgments.** -/
theorem BlockCertSel.toTerm {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (h : VLean.FamilySoundness.NestedSelectedBlock.BlockCertSel env block np p s params holes rd Ms g Q) :
    BlockCertTyped termTy headNf termCmp env block np p s params holes rd Ms g Q :=
  BlockCertSel.toTypedG embedTerm h

/-- **The actual declaration check accepts a strict block certificate through the relaxed
architecture**: the strict certificate, embedded at the term judgments, with the checker's run
interfaces proved once for them. -/
theorem checkDecl_of_sel_term {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : VLean.FamilySoundness.NestedSelectedBlock.BlockCertSel env block np p s params holes rd Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ()) (hwf : EnvWF env) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  checkDecl_of_typed_prefixWF termInfer_termCmp_run headNf_run termCmp_sound (BlockCertSel.toTerm cert) read
    pins hwf

end Term

end VLean.FamilySoundness.NestedTypedEmbedding
