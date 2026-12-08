import Proof.Families.NestedSelectedGenRec
import Proof.Families.NestedLiteralRules

/-!
# The public nested block, assembled under the selection gate

`BlockCert` (`NestedLiteralBlock`) requires every recorded row of a constructor's name to match every
class holding that constructor. A container instantiated at several keys records rows of one name at
each key, and a class matches only its own. `RowSelectOK` is the row predicate for that: each row is,
for every class holding its constructor, a literal match or apart (`KeyApart`), and the public-row
readings (`RowP`, `RowMatchLiteral`) are required only where the row matches the class of the public
constructor. `BlockCertSel` is `BlockCert` with that predicate; the actual `checkBlock` and
`checkDecl` accept from it, the first pass through `pass_of_literal` at `RowSelectOK` and the tail
through `tail_of_select`. The own-row reading (each public constructor has a recorded row matching its
class) is an explicit input.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSelectedBlock
open ConLeche VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralFormers VLean.FamilySoundness.NestedLiteralCtors
  VLean.FamilySoundness.NestedLiteralMajors VLean.FamilySoundness.NestedLiteralStream
  VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralFinish
  VLean.FamilySoundness.NestedLiteralGenRec VLean.FamilySoundness.NestedLiteralMatching
  VLean.FamilySoundness.NestedPublicRows VLean.FamilySoundness.NestedPublicGenerator
  VLean.FamilySoundness.NestedActualGenerator VLean.FamilySoundness.NestedLiteralBlock
  VLean.FamilySoundness.NestedUnarySelection VLean.FamilySoundness.NestedSelectedGenRec
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralSeeds VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWalkRows

/-- **The row predicate of the selection gate**: for every class holding the row's constructor, the
row is a literal match or apart; and where it matches the class of a public constructor of the same
name, it is a public row of it with literal leaf matches. -/
def RowSelectOK (env : Env) (p : BlockShape) (s : ConLeche.Level) (g : ClassGen) (rd : ClassRead)
    (Ms : List TargetMajor) (e : NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) M e.lvls e.ds ∨
    KeyApart (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
      (Ms.getD c default) e.lvls e.ds →
    RowP (p.withSort s) g rd c x e ∧
      RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e

/-- **The first pass at the selection predicate.** -/
structure PassCertSel (env : Env) (p : BlockShape) (s : ConLeche.Level) (params holes : List ConLeche.Expr)
    (rd : ClassRead) (Ms : List TargetMajor) (g : ClassGen) : Prop where
  formers : FormerCert env p s params
  ctors : ∀ m ∈ p.members, ∀ c ∈ m.ctors,
    CtorLiteral (formerEnv env p s (blockIsRec p)) (formerEnv env p s (blockIsRec p)) m.cvT.name p.lps
      p.nP m.nIdx s (p.withSort s).isProp p.large m.cvT c.1 c.2
  classes : ClassesCert (formerEnv env p s (blockIsRec p)) (p.withSort s) params rd Ms
  root : RootCert (RowSelectOK env p s g rd Ms) (formerEnv env p s (blockIsRec p)) (p.withSort s) params holes
  seeds : ∀ seed ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      holes Ms,
    SeedCert (RowSelectOK env p s g rd Ms) (formerEnv env p s (blockIsRec p))
      ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) seed

/-- **The whole block under the selection gate.** -/
structure BlockCertSel (env : Env) (block : List ConstantInfo) (np : Nat) (p : BlockShape)
    (s : ConLeche.Level) (params holes : List ConLeche.Expr) (rd : ClassRead) (Ms : List TargetMajor)
    (g : ClassGen) (Q : List ProjTable) : Prop where
  nodup : (p.allCtors.map (·.1.name)).Nodup ∧ p.memberNames.Nodup
  bools : boolTrueName ∉ p.memberNames ∧ boolFalseName ∉ p.memberNames
  pass : PassCertSel env p s params holes rd Ms g
  indices : ∀ m ∈ p.members, ∃ tfvs trest,
    openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      IndicesLiteral (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs
  generator : GenCert env p s params rd Ms g
  stream : StreamCert p s rd Ms
  tables : blockTables p p.members = some Q
  projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t
  params : indParamsOk np block = true
  names : basisNamesOk (.indDecl block np) = true
  iota : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
    RulePartsLiteral (env.pushDelta (blockConstants p) Q).find? rc.cvR rc.mI rc.rP i
      {rl with fire := recFire p rc}

/-- An all-match row is a selection row: the old predicate gives the new one. -/
theorem RowOK.toSelect {env : Env} {p : BlockShape} {s : ConLeche.Level} {g : ClassGen} {rd : ClassRead}
    {Ms : List TargetMajor} {e : NestCtorNf} (h : RowOK env p s g rd Ms e) :
    RowSelectOK env p s g rd Ms e :=
  ⟨fun M hM hc => Or.inl (h.1 M hM hc), fun c x hx hc _ => h.2 c x hx hc⟩

open Classical in
theorem keyRows_match {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {table : List NestCtorNf} {e : NestCtorNf} (h : e ∈ keyRows env p formerTys M table) :
    KeyMatchLiteral env p formerTys M e.lvls e.ds := by
  unfold keyRows at h
  obtain ⟨-, h2⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.2

/-- **The actual `checkBlock` accepts the public nested block**, from its finite certificate, the
recursor records' pins and the own-row reading of the pass's table (every public constructor has a
recorded row). -/
theorem checkBlock_of_select {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCertSel env block np p s params holes rd Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds) :
    checkBlock (pureOps .verified) env block p = .ok (env.pushDelta (blockConstants p) Q) := by
  have hdecl := readBlock_declared read
  obtain ⟨hred, -⟩ := reduceMembers_of_literal (env := env) (nP := p.nP) (s := s) p.members hdecl
    cert.pass.formers.telescopes
  obtain ⟨q, hq, e1, e2, e3, e4, e5, hP⟩ := pass_of_literal (blockIsRec p) cert.pass.formers
    cert.pass.ctors cert.pass.classes cert.pass.root cert.pass.seeds
  obtain ⟨env₁, p₁, kinds, params', rd', cls', tbl'⟩ := q
  simp only at e1 e2 e3 e4 e5 hP
  subst e1 e2 e3 e4 e5
  have tail := tail_of_select cert.pass.formers.nonempty cert.indices cert.generator cert.stream
    cert.projections pins kinds tbl'
    (fun M hM e he hc => (hP e he).1 M hM hc)
    (fun c x hx e he hc => (hP e (mem_keyRows he).1).2 c x hx hc (keyRows_match he))
    (own _ hq)
  unfold checkBlock
  simp only [cert.nodup, cert.bools, and_self, ite_true, bind, Except.bind, hred, pure, Except.pure]
  change (do
    let q ← checkBlockPass (pureOps .verified) env p (blockIsRec p)
    let Q' ← unwrapOr (blockTables p p.members) (.internal "direct structure: projection bodies")
    checkBlockTail (pureOps .verified) block q Q'
    pure (env.pushDelta (blockConstants p) Q')) = _
  rw [hq]
  simp only [bind, Except.bind, unwrapOr, cert.tables, tail, pure, Except.pure]

/-- **The actual declaration check accepts the public nested block**: the block's acceptance, the
parameter and basis-name guards, and the iota readings of every rule at the installed environment. -/
theorem checkDecl_of_select {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCertSel env block np p s params holes rd Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  declaration_of_block cert.params read (checkBlock_of_select cert read pins own) cert.iota cert.names


/-! ## The old gate is a special case -/

/-- A walk certified at one row predicate is certified at any predicate the first implies. -/
theorem _root_.VLean.Families.NestedLiteralWalkRows.LiteralWalkP.mono {P Q : NestCtorNf → Prop} (hPQ : ∀ e, P e → Q e) {env : Env} {ctx : NestCtx}
    {n : Nat} {J : PosJR} (h : LiteralWalkP P env ctx n J) : LiteralWalkP Q env ctx n J := by
  induction h with
  | const hlit hocc => exact .const hlit hocc
  | pi hocc ha hm hb ihb => exact .pi hocc ha hm ihb
  | hole hlit hocc hfn hlo hhi hlen hfree => exact .hole hlit hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har => exact .frameHole hlit hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm hfr ihfr =>
    exact .cont hlit hocc hfn hnm hC hlen hquot hidx hds hdsw hsc hnI hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm ihwalk
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hinfer hrow hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    exact .ctorsCons hnd hcrest hinfer (hPQ _ hrow) hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ ha hm₃ hb ihha ihhb => exact .teleCons hm₁ ihha hm₃ ihhb

theorem _root_.VLean.FamilySoundness.NestedLiteralPass.RootCert.mono {P Q : NestCtorNf → Prop} (hPQ : ∀ e, P e → Q e) {env : Env} {p : BlockShape}
    {params holes : List ConLeche.Expr} (h : RootCert P env p params holes) :
    RootCert Q env p params holes :=
  ⟨h.head, h.holesRead, h.uniform,
    fun cs hcs => by
      obtain ⟨n, h1, h2⟩ := h.walk cs hcs
      exact ⟨n, h1, h2.mono hPQ⟩,
    fun cs hcs ctor hctor => by
      obtain ⟨crest, m, ks, nds, cur, h1, h2, h3⟩ := h.fields cs hcs ctor hctor
      exact ⟨crest, m, ks, nds, cur, h1, h2.mono hPQ, h3⟩⟩

theorem seedCert_mono {P Q : NestCtorNf → Prop} (hPQ : ∀ e, P e → Q e) {env : Env} {ctx : NestCtx}
    {sd : NestKey × Nat} (h : SeedCert P env ctx sd) : SeedCert Q env ctx sd := by
  obtain ⟨nI, cty, n, grp, h1, h2, h3, h4, h5⟩ := h
  exact ⟨nI, cty, n, grp, h1, h2, h3.mono hPQ, h4, h5⟩

/-- **A certificate at the all-match gate is one at the selection gate.** -/
theorem blockCert_toSelect {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCert env block np p s params holes rd Ms g Q) :
    BlockCertSel env block np p s params holes rd Ms g Q where
  nodup := cert.nodup
  bools := cert.bools
  pass := ⟨cert.pass.formers, cert.pass.ctors, cert.pass.classes,
    cert.pass.root.mono fun _ h => RowOK.toSelect h,
    fun sd hsd => seedCert_mono (fun _ h => RowOK.toSelect h) (cert.pass.seeds sd hsd)⟩
  indices := cert.indices
  generator := cert.generator
  stream := cert.stream
  tables := cert.tables
  projections := cert.projections
  params := cert.params
  names := cert.names
  iota := cert.iota

end VLean.FamilySoundness.NestedSelectedBlock
