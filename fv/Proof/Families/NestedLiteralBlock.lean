import Proof.Families.NestedLiteralPass
import Proof.Families.NestedLiteralGenRec
import Proof.Families.NestedLiteralFinish
import Proof.Families.NestedLiteralStream
import Proof.Families.NestedLiteralRules

/-!
# The public nested block, assembled from a finite literal certificate

`BlockCert` collects, over a parsed block `p₀` of an environment, every finite reading the actual
`checkBlock` needs: the first pass (`pass_of_literal`), the index sorts, the generated recursor stage
(`genRecCheck_ok`), the stream comparison, the K flags, the projections and the declaration guards.
A table row satisfies one predicate `RowOK`, which bundles the per-row key matching of every class
(`KeyMatchLiteral`) and the public-row readings of every constructor with the same constructor
(`RowP`, `RowMatchLiteral`). There is no run of a checker operation or stage among the fields. The
recursor records' pins (`targetRecPins`) stay an explicit theorem input; the own-row reading (every
public constructor has a recorded row) is one more input, over the pass's table.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralBlock
open ConLeche VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralFormers VLean.FamilySoundness.NestedLiteralCtors
  VLean.FamilySoundness.NestedLiteralMajors VLean.FamilySoundness.NestedLiteralStream
  VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralFinish
  VLean.FamilySoundness.NestedLiteralGenRec VLean.FamilySoundness.NestedLiteralMatching
  VLean.FamilySoundness.NestedPublicRows VLean.FamilySoundness.NestedPublicGenerator
  VLean.FamilySoundness.NestedActualGenerator
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralSeeds

/-- The constructors' environment of a block read at sort `s`. -/
def ctorEnv (env : Env) (p : BlockShape) (s : ConLeche.Level) : Env :=
  consBlockCtors (p.withSort s).nP (p.withSort s).ctorGroups (formerEnv env p s (blockIsRec p))

/-- **The row predicate**: a recorded row matches every class whose constructors it names
(`KeyMatchLiteral`), and is a public row, with literal leaf matches, of every public constructor of
the same name. -/
def RowOK (env : Env) (p : BlockShape) (s : ConLeche.Level) (g : ClassGen) (rd : ClassRead)
    (Ms : List TargetMajor) (e : NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    RowP (p.withSort s) g rd c x e ∧
      RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e

/-- **The first pass**, as `pass_of_literal` reads it, at the row predicate `RowOK`. -/
structure PassCert (env : Env) (p : BlockShape) (s : ConLeche.Level) (params holes : List ConLeche.Expr)
    (rd : ClassRead) (Ms : List TargetMajor) (g : ClassGen) : Prop where
  formers : FormerCert env p s params
  ctors : ∀ m ∈ p.members, ∀ c ∈ m.ctors,
    CtorLiteral (formerEnv env p s (blockIsRec p)) (formerEnv env p s (blockIsRec p)) m.cvT.name p.lps
      p.nP m.nIdx s (p.withSort s).isProp p.large m.cvT c.1 c.2
  classes : ClassesCert (formerEnv env p s (blockIsRec p)) (p.withSort s) params rd Ms
  root : RootCert (RowOK env p s g rd Ms) (formerEnv env p s (blockIsRec p)) (p.withSort s) params holes
  seeds : ∀ seed ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      holes Ms,
    SeedCert (RowOK env p s g rd Ms) (formerEnv env p s (blockIsRec p))
      ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) seed

/-- **The generated recursor stage's finite readings** (the hypotheses of `genRecCheck_ok` other than
the pins and the table's: the public generator input, the elimination guard, the classes' agreement,
the pure readings of the minor slots, and the recursor records' gates). -/
structure GenCert (env : Env) (p : BlockShape) (s : ConLeche.Level) (params : List ConLeche.Expr) (rd : ClassRead)
    (Ms : List TargetMajor) (g : ClassGen) : Prop where
  gen : pubGen (mkFEnv (ctorEnv env p s)) (p.withSort s) params rd = some g
  nested : (p.withSort s).recs.any (fun rc => !(rc.tgt < (p.withSort s).k)) = true
  large : (p.withSort s).large = false ∨ blockLargeElimAllowed (p.withSort s) true = true
  classes : Ms.map stripM = g.cls.map stripM
  slot : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
    ∃ s' ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s', ihs)
  kinds : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → x.kinds.length = x.nF
  minors : (rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum
  records : (p.withSort s).recs.length = rd.recCls.length
  consts : ∀ rc ∈ (p.withSort s).recs,
    ConstantSyntax (ctorEnv env p s) rc.cvR ∧ ∃ u, LiteralInfer (ctorEnv env p s) 0 rc.cvR.type (.sort u)
  types : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    (rc.tgt = (g.cls.getD c default).member.getD (p.withSort s).k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type
  rules : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    RulesCertified (mkFEnv (ctorEnv env p s))
      (classFeR (p.withSort s) g.cls ((p.withSort s).recs.map (·.cvR)) rd.recCls (mkFEnv (ctorEnv env p s))) g
      (classRecOf rd.recCls ((p.withSort s).recs.map (·.cvR))) rc c

/-- **The stream comparison's finite readings**, at the classes. -/
structure StreamCert (p : BlockShape) (s : ConLeche.Level) (rd : ClassRead) (Ms : List TargetMajor) : Prop where
  isK : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    rc.isK = recKExpected (p.withSort s) (Ms.getD c default)
  shape : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    rc.rules.map (fun r => (r.ctor, r.nfields)) =
      (Ms.getD c default).ctors.map (fun x => (x.1.name, x.2))
  major : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire (Ms.getD c default) rc.rP) = true
  binders : ∀ rc ∈ (p.withSort s).recs, ∀ r ∈ rc.rules, (r.rhs.stripLams (rc.rP + r.nfields)).isSome = true

/-- **The whole block**: the guards, the first pass, the index sorts, the generated recursor stage, the
stream comparison, the projections and the declaration's iota readings. -/
structure BlockCert (env : Env) (block : List ConstantInfo) (np : Nat) (p : BlockShape) (s : ConLeche.Level)
    (params holes : List ConLeche.Expr) (rd : ClassRead) (Ms : List TargetMajor) (g : ClassGen)
    (Q : List ProjTable) : Prop where
  nodup : (p.allCtors.map (·.1.name)).Nodup ∧ p.memberNames.Nodup
  bools : boolTrueName ∉ p.memberNames ∧ boolFalseName ∉ p.memberNames
  pass : PassCert env p s params holes rd Ms g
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

/-! ## Helpers -/

theorem pairs_map {α β : Type} {R : α → β → Prop} (f : α → β) :
    ∀ (L : List α), (∀ a ∈ L, R a (f a)) → Pairs R L (L.map f)
  | [], _ => .nil
  | a :: L, h => .cons (h a (List.mem_cons_self ..))
      (pairs_map f L (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem pairs_zip {α γ β : Type} {R : α → β → Prop} (f : α → γ → β) :
    ∀ (L : List α) (C : List γ), L.length = C.length →
      (∀ (r : Nat) a c, L[r]? = some a → C[r]? = some c → R a (f a c)) →
      Pairs R L ((L.zip C).map fun q => f q.1 q.2)
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, c :: C, h, hr => by
    have tail := pairs_zip f L C (by simpa using h) (fun r a' c' ha hc => hr (r + 1) a' c' (by simpa using ha) (by simpa using hc))
    exact .cons (hr 0 a c rfl rfl) tail

theorem selected_ctors (tbl : List NestCtorNf) (Ms : List TargetMajor) (c : Nat) :
    ((selectedClasses tbl Ms).getD c default).ctors = (Ms.getD c default).ctors := by
  rw [getD_selected]

/-! ## The tail -/

theorem tail_of_cert {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCert env block np p s params holes rd Ms g Q)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (kinds : List (List (List NestFieldKind))) (tbl : Array NestCtorNf)
    (hP : ∀ e ∈ tbl.toList, RowOK env p s g rd Ms e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl.toList, e.ctor = x.cv.name) :
    checkBlockTail (pureOps .verified) block
      ⟨formerEnv env p s (blockIsRec p), p.withSort s, kinds, params, rd, Ms, tbl⟩ Q = .ok () := by
  have idx := checkBlockIdxSorts_of_literal (env₁ := formerEnv env p s (blockIsRec p))
    (p := p.withSort s) (p.withSort s).members cert.indices
  have hk : 0 < (p.withSort s).k := by
    have := cert.pass.formers.nonempty
    show 0 < p.members.length
    exact List.length_pos_iff.mpr this
  have hlarge : ((p.withSort s).large && !blockLargeElimAllowed (p.withSort s)
      (blockNestedBit (p.withSort s) kinds || Ms.any (·.member.isNone))) = false := by
    have hn : blockNestedBit (p.withSort s) kinds = true := by
      simp only [blockNestedBit, cert.generator.nested, Bool.or_true]
    rw [hn]
    rcases cert.generator.large with h | h
    · simp only [h, Bool.false_and]
    · simp only [Bool.true_or, h, Bool.not_true, Bool.and_false]
  have hmatch : MatchesTable (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
      Ms tbl.toList := fun M hM e he hc => (hP e he).1 M hM hc
  have hrows : ∀ e ∈ tbl.toList, ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      e.ctor = x.cv.name → RowP (p.withSort s) g rd c x e ∧
        RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e :=
    fun e he c x hx hc => (hP e he).2 c x hx hc
  have gen := genRecCheck_ok (env := ctorEnv env p s) (p := p.withSort s)
    (nestedBit := blockNestedBit (p.withSort s) kinds) (params := params) (tbl := tbl.toList)
    (rd := rd) (Ms0 := Ms) (block := block) (g := g) cert.generator.gen pins hk hlarge
    cert.generator.classes hmatch hrows hown cert.generator.slot cert.generator.kinds
    cert.generator.minors cert.generator.records cert.generator.consts cert.generator.types
    cert.generator.rules
  have hpair : ∀ (r : Nat) (rc : RecShape) (c : Nat), (p.withSort s).recs[r]? = some rc →
      rd.recCls[r]? = some c →
      (rc.cvR, (selectedClasses tbl.toList Ms).getD c default, rc.rules.map (·.rhs)).2.1 =
        (selectedClasses tbl.toList Ms).getD c default := fun _ _ _ _ _ => rfl
  have hK : streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs
      ((((p.withSort s).recs).zip rd.recCls).map fun q =>
        (q.1.cvR, (selectedClasses tbl.toList Ms).getD q.2 default, q.1.rules.map (·.rhs))) = .ok () := by
    refine streamKCheck_of_literal (pairs_zip (R := fun rc g => rc.isK = recKExpected (p.withSort s) g.2.1)
      (fun rc c => (rc.cvR, (selectedClasses tbl.toList Ms).getD c default, rc.rules.map (·.rhs)))
      (p.withSort s).recs rd.recCls cert.generator.records ?_)
    intro r rc c hr hc
    show rc.isK = recKExpected (p.withSort s) ((selectedClasses tbl.toList Ms).getD c default)
    rw [getD_selected]
    exact cert.stream.isK r rc c hr hc
  have hS : ∀ fe : FEnv, streamRecsCheck (m := CheckM) (pureOps .verified) fe (p.withSort s).recs
      ((((p.withSort s).recs).zip rd.recCls).map fun q =>
        (q.1.cvR, (selectedClasses tbl.toList Ms).getD q.2 default, q.1.rules.map (·.rhs))) = .ok () := by
    intro fe
    refine streamRecsCheck_of_literal (pairs_zip (R := RecLiteral)
      (fun rc c => (rc.cvR, (selectedClasses tbl.toList Ms).getD c default, rc.rules.map (·.rhs)))
      (p.withSort s).recs rd.recCls cert.generator.records ?_)
    intro r rc c hr hc
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show rc.rules.map (fun r => (r.ctor, r.nfields)) =
        ((selectedClasses tbl.toList Ms).getD c default).ctors.map (fun x => (x.1.name, x.2))
      rw [selected_ctors]
      exact cert.stream.shape r rc c hr hc
    · show streamNestedOk rc.cvR.type rc.mI rc.rP
        (generatedFire ((selectedClasses tbl.toList Ms).getD c default) rc.rP) = true
      rw [getD_selected]
      exact cert.stream.major r rc c hr hc
    · refine pairs_map (R := RuleLiteral rc.rP) (fun r => r.rhs) rc.rules (fun r hr' => ⟨rfl, ?_⟩)
      exact cert.stream.binders rc (List.mem_of_getElem? hr) r hr'
  have hT : checkBlockTables (m := CheckM) (ctorEnv env p s) Q = .ok () :=
    tables_of_literal Q cert.projections
  unfold checkBlockTail
  simp only [idx, bind, Except.bind, pure, Except.pure]
  change (do
    let out ← genRecCheck (pureOps .verified) (mkFEnv (ctorEnv env p s)) (p.withSort s)
      (blockNestedBit (p.withSort s) kinds) params tbl.toList rd Ms block
    streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs out
    streamRecsCheck (pureOps .verified) (mkFEnv (consBlockRecsT (p.withSort s) 0 out (ctorEnv env p s)))
      (p.withSort s).recs out
    checkBlockTables (ctorEnv env p s) Q) = _
  rw [gen]
  simp only [bind, Except.bind, hK, hS, hT, pure, Except.pure]

/-! ## The block and the declaration -/

/-- **The actual `checkBlock` accepts the public nested block**, from its finite certificate, the
recursor records' pins and the own-row reading of the pass's table (every public constructor has a
recorded row). -/
theorem checkBlock_of_cert {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCert env block np p s params holes rd Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name) :
    checkBlock (pureOps .verified) env block p = .ok (env.pushDelta (blockConstants p) Q) := by
  have hdecl := readBlock_declared read
  obtain ⟨hred, -⟩ := reduceMembers_of_literal (env := env) (nP := p.nP) (s := s) p.members hdecl
    cert.pass.formers.telescopes
  obtain ⟨q, hq, e1, e2, e3, e4, e5, hP⟩ := pass_of_literal (blockIsRec p) cert.pass.formers
    cert.pass.ctors cert.pass.classes cert.pass.root cert.pass.seeds
  obtain ⟨env₁, p₁, kinds, params', rd', cls', tbl'⟩ := q
  simp only at e1 e2 e3 e4 e5 hP
  subst e1 e2 e3 e4 e5
  have tail := tail_of_cert cert pins kinds tbl' hP (own _ hq)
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
theorem checkDecl_of_cert {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable} (cert : BlockCert env block np p s params holes rd Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  declaration_of_block cert.params read (checkBlock_of_cert cert read pins own) cert.iota cert.names

end VLean.FamilySoundness.NestedLiteralBlock
