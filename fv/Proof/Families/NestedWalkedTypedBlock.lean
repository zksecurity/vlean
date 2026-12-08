import Proof.Families.NestedWalkedTypedGenRec
import Proof.Families.NestedTypedBlock
import Proof.Families.NestedLiteralRules

/-!
# The public nested block over walked data, under the selection gate at typed judgments

`NestedTypedBlock` assembles the block at the public generator `pubGen`, whose constructors' walked
telescope is the declared specialization, and a selection row predicate whose public rows are related
to that declared specialization (`RowP`). Here the generator is `pubGenWithData` (a finite walked
datum per class and constructor) and the selected rows are related to the walked datum
(`RowRef … x.tyN`), so a walked datum that differs from the declared specialization is supported. The
tail is `NestedWalkedTypedGenRec.tail_of_selectWalked_typed`; the first pass and the typed judgments
are those of `NestedTypedBlock`. `TypingRun`, `NormalizationRun` and `CmpSound` are proof-side
hypotheses; no certificate field is a run of a checker operation.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedWalkedTypedBlock
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTypedPass VLean.FamilySoundness.NestedTypedGenRec
  VLean.FamilySoundness.NestedTypedBlock
  VLean.FamilySoundness.NestedWalkedTypedGenRec VLean.FamilySoundness.NestedWalkedGenerator
  VLean.FamilySoundness.NestedWalkedGenRec
  VLean.FamilySoundness.NestedLiteralInference VLean.FamilySoundness.NestedLiteralFormers
  VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralMajors
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedLiteralPass
  VLean.FamilySoundness.NestedLiteralFinish VLean.FamilySoundness.NestedLiteralGenRec
  VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicGenerator VLean.FamilySoundness.NestedActualGenerator
  VLean.FamilySoundness.NestedLiteralBlock VLean.FamilySoundness.NestedUnarySelection
  VLean.FamilySoundness.NestedSelectedGenRec VLean.FamilySoundness.NestedSelectedBlock
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralSeeds VLean.FamilySoundness.NestedLiteralOwn
  VLean.FamilySoundness.NestedSelectedOwn VLean.Families.NestedOwnRows ConLeche.Model

variable {data : List (List ConLeche.Expr)}

/-- **The row predicate of the selection gate over walked data**: as `RowSelectOK`, but a row that
matches the class of a public constructor is related to that constructor's walked datum `x.tyN`. -/
def RowSelectOKWalked (env : Env) (p : BlockShape) (s : ConLeche.Level) (g : ClassGen) (rd : ClassRead)
    (Ms : List TargetMajor) (e : NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) M e.lvls e.ds ∨
    KeyApart (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
      (Ms.getD c default) e.lvls e.ds →
    RowRef (p.withSort s) g rd c x x.tyN e ∧
      RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e

/-- **A public constructor is a constructor of its class**, at the generator over walked data. -/
theorem class_ctor_mem_walked {fe : FEnv} {p : BlockShape} {params : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen}
    (hgen : pubGenWithData fe p params rd data = some g)
    (hMs : Ms.map stripM = g.cls.map stripM)
    {c : Nat} {x : ClassCtor} (hx : x ∈ g.ctors.getD c []) :
    c < Ms.length ∧ (x.cv, x.nF) ∈ (Ms.getD c default).ctors := by
  obtain ⟨-, -, -, -, -, hctrs, -, -⟩ := pubGenWithData_spec hgen
  obtain ⟨hcl, hcs⟩ := pubCtorsWith_spec hctrs
  have hlen : Ms.length = g.cls.length := by simpa using congrArg List.length hMs
  have hc : c < Ms.length := by
    refine Nat.lt_of_not_le fun hge => ?_
    have : g.ctors.getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at hx; exact absurd hx (by simp)
  refine ⟨hc, ?_⟩
  have hMA : MajorsAgree Ms g := fun t => by
    have := congrArg (fun L => L.getD t default) hMs
    simpa only [getD_strip] using this
  have h1 := (majorsAgree_fields hMA c).2.2.2.2.2.1
  obtain ⟨halign, -⟩ := hcs c (by omega)
  rw [h1, halign]
  exact List.mem_map_of_mem hx

/-- **The first pass at a typed judgment and the selection predicate.** -/
structure PassCertWalkedTyped (Ty : Typing) (NF : Normalization) (cmp : Cmp) (env : Env) (p : BlockShape)
    (s : ConLeche.Level) (params holes : List ConLeche.Expr) (rd : ClassRead) (Ms : List TargetMajor)
    (g : ClassGen) : Prop where
  formers : FormerCertTyped Ty env p s params
  ctors : ∀ m ∈ p.members, ∀ c ∈ m.ctors,
    CtorTyped Ty (formerEnv env p s (blockIsRec p)) (formerEnv env p s (blockIsRec p)) m.cvT.name p.lps
      p.nP m.nIdx s (p.withSort s).isProp p.large m.cvT c.1 c.2
  classes : ClassesCertTyped Ty cmp (formerEnv env p s (blockIsRec p)) (p.withSort s) params rd Ms
  root : RootCertTyped Ty NF (FamilyKeyTyped Ty cmp) (RowSelectOKWalked env p s g rd Ms)
    (formerEnv env p s (blockIsRec p)) (p.withSort s) params holes
  seeds : ∀ seed ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      holes Ms,
    SeedCertTyped Ty NF (FamilyKeyTyped Ty cmp) (RowSelectOKWalked env p s g rd Ms)
      (formerEnv env p s (blockIsRec p))
      ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) seed

/-- **The whole block under the selection gate at typed judgments.** -/
structure BlockCertWalkedTyped (Ty : Typing) (NF : Normalization) (cmp : Cmp) (env : Env)
    (block : List ConstantInfo) (np : Nat) (p : BlockShape) (s : ConLeche.Level)
    (params holes : List ConLeche.Expr) (rd : ClassRead) (data : List (List ConLeche.Expr))
    (Ms : List TargetMajor) (g : ClassGen) (Q : List ProjTable) : Prop where
  nodup : (p.allCtors.map (·.1.name)).Nodup ∧ p.memberNames.Nodup
  bools : boolTrueName ∉ p.memberNames ∧ boolFalseName ∉ p.memberNames
  pass : PassCertWalkedTyped Ty NF cmp env p s params holes rd Ms g
  indices : ∀ m ∈ p.members, ∃ tfvs trest,
    openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      IndicesTyped Ty (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs
  generator : GenCertWalkedTyped Ty env p s params rd data Ms g
  stream : StreamCert p s rd Ms
  tables : blockTables p p.members = some Q
  projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t
  params : indParamsOk np block = true
  names : basisNamesOk (.indDecl block np) = true
  iota : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
    RulePartsLiteral (env.pushDelta (blockConstants p) Q).find? rc.cvR rc.mI rc.rP i
      {rl with fire := recFire p rc}

/-- **The actual `checkBlock` accepts the block** from its typed certificate, the recursor records'
pins and the own matching rows of the pass's table. -/
theorem checkBlock_of_walked_typed {Ty : Typing} {NF : Normalization} {cmp : Cmp}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (sound : CmpSound .verified cmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertWalkedTyped Ty NF cmp env block np p s params holes rd data Ms g Q)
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
  obtain ⟨q, hq, e1, e2, e3, e4, e5, hP⟩ := pass_of_typed typed normal sound (blockIsRec p)
    cert.pass.formers cert.pass.ctors cert.pass.classes cert.pass.root cert.pass.seeds
  obtain ⟨env₁, p₁, kinds, params', rd', cls', tbl'⟩ := q
  simp only at e1 e2 e3 e4 e5 hP
  subst e1 e2 e3 e4 e5
  have tail := tail_of_selectWalked_typed typed cert.pass.formers.nonempty cert.indices cert.generator
    cert.stream cert.projections pins kinds tbl'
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

/-- **The actual declaration check accepts the block.** -/
theorem checkDecl_of_walked_typed {Ty : Typing} {NF : Normalization} {cmp : Cmp}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (sound : CmpSound .verified cmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertWalkedTyped Ty NF cmp env block np p s params holes rd data Ms g Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  declaration_of_block cert.params read (checkBlock_of_walked_typed typed normal sound cert read pins own)
    cert.iota cert.names


section Own
variable {Ty : Typing} {NF : Normalization} {cmp : Cmp} (typed : TypingRun Ty)
  (normal : NormalizationRun NF) (sound : CmpSound .verified cmp)
include typed normal sound

/-- **The pass's runs, explicitly**: the root run, the seeds' run from its state, and the table the
pass records is the final state's. -/
theorem pass_runs_walked_typed {env : Env} {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} (pass : PassCertWalkedTyped Ty NF cmp env p s params holes rd Ms g) :
    ∃ outs st₀ st₁,
      nestRoot (pureOps .verified) (formerEnv env p s (blockIsRec p))
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        (p.withSort s).memberCtors {} = .ok (outs, st₀) ∧
      nestSeeds (pureOps .verified) (formerEnv env p s (blockIsRec p))
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        (classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes Ms)
        st₀ = .ok st₁ ∧
      ∀ q, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q → q.tbl = st₁.ctorNfs := by
  have formerRun := pass.formers.run typed (blockIsRec p)
  have ctorRun := checkBlockCtors_of_typed typed (p := p.withSort s) p.members pass.ctors
  have classRun := pass.classes.run typed sound
  have ctxRun := pass.root.context
  obtain ⟨outs, pos, rootRun, inv⟩ := pass.root.run typed normal (keyTypingRun_of_spineBy typed sound)
  obtain ⟨st, seedRun, stInv⟩ := nestSeeds_typedRows typed normal (keyTypingRun_of_spineBy typed sound) _ pos inv pass.seeds
  obtain ⟨cv', params', body', holes', outs', head', opened', holesRead', _, root', _, _, _⟩ :=
    checkBlockPositivity_inv (show PositivityRun (pureOps .verified) (formerEnv env p s (blockIsRec p))
      (formerEnv env p s (blockIsRec p)).find? (p.withSort s) (nestOutKinds outs)
      (outs.map (·.map (·.2))) pos from ⟨outs, rootRun, rfl, rfl⟩)
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  rw [head] at head'
  obtain rfl := Option.some.inj head'
  rw [opened] at opened'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj opened')
  rw [pass.root.holesRead] at holesRead'
  obtain rfl := Option.some.inj holesRead'
  refine ⟨outs', pos, st, root', seedRun, ?_⟩
  intro q hq
  have membersEq : (p.withSort s).members = p.members := rfl
  have ctxParams : ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params = params := rfl
  simp only [checkBlockPass, formerRun, membersEq, ctorRun, ctxRun, ctxParams, classRun, rootRun,
    seedRun, bind, Except.bind, pure, Except.pure] at hq
  have := Except.ok.inj hq
  rw [← this]


/-- **Own rows**: every public constructor of the generator input has a recorded row in the pass's
table. The finite structural premises are the context's (stored types without free variables, whnf
keeps scopes) and the seeds' (their parameters read the canonical variables and the holes, closed
and below the walk's depth). -/
theorem own_match_of_walked_typed {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertWalkedTyped Ty NF cmp env p s params holes rd Ms g) (gen : GenCertWalkedTyped Ty env p s params rd data Ms g)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?))
    (scopes : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) :
    ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds := by
  intro q hq c x hx
  obtain ⟨outs, st₀, st₁, hroot, hseeds, hqtbl⟩ := pass_runs_walked_typed typed normal sound pass
  rw [hqtbl q hq]
  obtain ⟨hcM, hxM⟩ := class_ctor_mem_walked gen.gen gen.classes hx
  have hh := pass.root.holesRead
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  have hlenPar : params.length = (p.withSort s).nP := Verify.openPisAtFvars_length _ opened
  have hroot' := nestRootOk_of_open (ctx := (p.withSort s).nestCtx params
    (formerEnv env p s (blockIsRec p)).find?) opened
  have hcl : ∀ cs ∈ (p.withSort s).memberCtors, ∀ y ∈ cs, y.1.type.hasFvar = false := by
    intro cs hcs y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcs
    exact (pass.ctors m hm y hy).guards.fvars
  have hpar : ∀ y ∈ params, Expr.WScoped
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y := by
    have hcv : cv ∈ (p.withSort s).formers := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans head)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    have hws := (ConLeche.openPisAtFvars_WScoped (p.withSort s).nP m.cvT.type 0 opened
      (Expr.WScoped.of_not_hasFvar (pass.formers.guards m hm).fvars)).1
    intro y hy
    refine Expr.WScoped.mono ?_ (hws y hy)
    show 0 + (p.withSort s).nP ≤ (p.withSort s).nP + (p.withSort s).memberNames.length
    omega
  have hok : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) holes Ms, SeedOk ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) sd := fun sd hsd =>
    seedOk_of_typed (pass.seeds sd hsd) (scopes sd hsd)
  obtain ⟨hseedsExt, hseedEntries⟩ := seed_entries hctx hroot' hwsc hh hpar hcl hroot hseeds hok
  obtain ⟨-, hrootEntries⟩ := root_entries hctx hroot' hwsc hh hpar hcl hroot
  have hMget : Ms.getD c default = Ms[c] := by
    simp [List.getD_eq_getElem?_getD, hcM]
  have hMmem : Ms.getD c default ∈ Ms := by rw [hMget]; exact List.getElem_mem hcM
  obtain ⟨key, -, hmaj, -⟩ := pairs_mem_right pass.classes.majors (Ms.getD c default) hMmem
  generalize hMdef : Ms.getD c default = M at hxM hMmem hmaj ⊢
  cases hmaj with
  | member I us args t m hmember hat hlev hparam =>
    have hcs : (p.withSort s).memberCtors[t]? = some m.ctors := by
      have hat' : p.members[t]? = some m := hat
      show (p.members.map (·.ctors))[t]? = _
      rw [List.getElem?_map, hat']
      rfl
    obtain ⟨nds, cur, hmemE⟩ := hrootEntries t m.ctors hcs (x.cv, x.nF) hxM
    obtain ⟨l, hl⟩ := hseedsExt
    refine ⟨_, by rw [hl]; exact List.mem_append_left _ hmemE, rfl, ?_⟩
    rw [rootEntry_form hroot' (x.cv, x.nF) nds cur]
    have hnp : params.take (p.withSort s).nP = params := by
      rw [← hlenPar]; exact List.take_length
    have hs := params_scope opened
    refine keyMatch_of_erased (by exact hlev) (fun a ha => ?_) ?_
    · exact hs a (List.mem_of_mem_take ha)
    · simp only [hnp]; exact erasedEqs_refl _
  | outside I us args np ctors cv caps ty sort notMember notQuot constructors arity scope nested stored
      literal inst sortEq sameLevel =>
    have hsd : nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np ∈ classSeeds ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes Ms := by
      unfold classSeeds
      exact List.mem_filterMap.mpr ⟨_, hMmem, by simp⟩
    obtain ⟨grp, ctors', hctors, hcn, hent⟩ := hseedEntries _ hsd
    obtain ⟨-, -, ⟨L, hL⟩, hlen, -, -⟩ := hok _ hsd
    have hfind : ∀ n, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).find? n =
        (⟨[], [], 0, [], [], .zero, (mkFEnv (formerEnv env p s (blockIsRec p))).find?, []⟩ : NestCtx).find? n :=
      fun n => (mkFEnv_find? _ n).symm
    have hcont : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) I =
        some (np, ctors) := by
      rw [nestContainer_find_congr hfind]
      exact constructors
    have hC : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us
          (args.take np) np).1.cname =
        some ((nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I
          us (args.take np) np).1.ds.length, ctors) := by
      show nestContainer _ I = _
      rw [hlen]
      exact hcont
    obtain ⟨nds, cur, hmemE⟩ := hent (x.cv, x.nF) (groupCtors_mem hctors hcn hC _ hxM)
    obtain ⟨hnm, hquot, -, hlen, hleaf, hbound⟩ := hok _ hsd
    have hform := seedEntry_form (ctx := (p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      (grpNews (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds
        (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) grp).reverse
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0 + grp.length)
      (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds x.1 nds cur (fun y hy => (hbound y hy).2)
    refine ⟨_, hmemE, hform.1, ?_⟩
    rw [hform.2.1, hform.2.2]
    have hsc : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ (p.withSort s).nP := by
      intro y hy
      have := List.all_eq_true.mp scope y hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this
    have hdsb : ∀ y ∈ args.take np, y.fvarsBelow
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP :=
      fun y hy => Expr.fvarB_le (hsc y hy).2
    have hpar' : ∀ i, i < ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP →
        ∃ ty, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params[i]? =
          some (.fvar i ty) := fun i hi => by
      exact params_index opened i hi
    refine keyMatch_of_erased rfl (fun a ha => ?_) (seed_readback hh hpar' hlenPar hdsb)
    exact ⟨(hsc a ha).1, by simpa [hlenPar] using (hsc a ha).2⟩


/-- **The seeds' parameters are scoped**, from the pass's classes, the context and the canonical
parameters (the seeds' `nestSeedOf` reading of the class parameters, which the major literals bound). -/
theorem seedScopes_of_pass_walked_typed {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertWalkedTyped Ty NF cmp env p s params holes rd Ms g)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)) :
    ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0 := by
  have hh := pass.root.holesRead
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  have hcv : cv ∈ (p.withSort s).formers := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans head)
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hcv
  have hfvF : m0.cvT.type.hasFvar = false := (pass.formers.guards m0 hm0).fvars
  have hlenP : params.length = (p.withSort s).nP := Verify.openPisAtFvars_length _ opened
  have hparN : ∀ y ∈ params, Expr.WScoped (p.withSort s).nP y := by
    intro y hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    have hw := (ConLeche.openPisAtFvars_WScoped (p.withSort s).nP m0.cvT.type 0 opened
      (Expr.WScoped.of_not_hasFvar hfvF)).1 y hy
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i y hi
    have hilt : i < (p.withSort s).nP := by
      rw [← hlenP]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hpar : ∀ y ∈ params, Expr.WScoped
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y :=
    fun y hy => Expr.WScoped.mono (by simp only [NestCtx.hiAt, BlockShape.nestCtx]; omega) (hparN y hy)
  have hholes := ConLeche.nestHoles_ok hctx hparN hh
  intro sd hsd x hx
  obtain ⟨M, hMmem, hMo, rfl⟩ := classSeeds_mem hsd
  obtain ⟨key, -, hmaj, -⟩ := pairs_mem_right pass.classes.majors M hMmem
  generalize hMdef : M = M' at hmaj hMo hx ⊢
  cases hmaj with
  | member I us args t m hmember hat hlev hparam => simp at hMo
  | outside I us args np ctors cv caps ty sort notMember notQuot constructors arity scope nested stored
      literal inst sortEq sameLevel =>
    have hsc : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ (p.withSort s).nP := by
      intro y hy
      have := List.all_eq_true.mp scope y hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this
    have hlenP' : ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params.length =
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP := hlenP
    have hds : ∀ y ∈ args.take np, y.fvarsBelow
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP :=
      fun y hy => Expr.fvarB_le (hsc y hy).2
    have hw := ConLeche.nestSeedOf_ds (I := I) (us := us) (nPc := np) hh hlenP' hds
    have hW : ∀ y ∈ (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes I us (args.take np) np).1.ds,
        Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y :=
      fun y hy => (hw y hy).2 (fun z hz => (hholes z hz).1) hpar
    have hB := ConLeche.nestSeedOf_closed (I := I) (us := us) (nPc := np) hh
      (fun a ha => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i _ hi
        exact ⟨_, ty, rfl⟩)
      (fun y hy => Expr.bvarB_le (Nat.le_of_eq (hsc y hy).1))
    refine ⟨fun hs' hh' l hl => ?_, hW x hx, ?_, ?_⟩
    · rw [hh] at hh'
      obtain rfl := Option.some.inj hh'
      exact (hw x hx).1 l hl
    · have := Expr.looseBVarsBounded_iff.mp (hB x hx)
      rw [Expr.bvarB_eq]; omega
    · rw [Expr.fvarB_eq]
      exact Expr.fvarsBelow_iff.mp (Expr.WScoped.fvarsBelow (hW x hx))

/-- **The context's scoping facts, from the former environment's well-formedness.** -/
theorem context_of_envWF_walked_typed {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertWalkedTyped Ty NF cmp env p s params holes rd Ms g) (hwf : EnvWF (formerEnv env p s (blockIsRec p))) :
    (∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w) ∧
    NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) :=
  ⟨fun _ _ _ h hs => ConLeche.whnf_WScoped hwf h hs,
    (ConLeche.nestCtx_ok_of_envWF hwf (p.withSort s) params
      (fun ms hms => (pass.formers.guards ms hms).fvars)).1⟩


/-- **The declaration check accepts the block at the selection gate**, from its certificate, the
pins and the structural scoping: the own matching rows are derived. -/
theorem checkDecl_of_walked_typed_structural {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertWalkedTyped Ty NF cmp env block np p s params holes rd data Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (hwsc : ∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?))
    (scopes : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  checkDecl_of_walked_typed typed normal sound cert read pins (own_match_of_walked_typed typed normal sound cert.pass cert.generator hwsc hctx scopes)

/-- **The same from the well-formedness of the installed former environment.** -/
theorem checkDecl_of_walked_typed_envWF {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertWalkedTyped Ty NF cmp env block np p s params holes rd data Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (hwf : EnvWF (formerEnv env p s (blockIsRec p))) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) := by
  obtain ⟨hwsc, hctx⟩ := context_of_envWF_walked_typed typed normal sound cert.pass hwf
  exact checkDecl_of_walked_typed_structural typed normal sound cert read pins hwsc hctx (seedScopes_of_pass_walked_typed typed normal sound cert.pass hctx)

/-- **The declaration check accepts the block at the selection gate**, from its certificate, the read,
the pins and the well-formedness of the prefix: nothing else. -/
theorem checkDecl_of_walked_typed_prefixWF {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertWalkedTyped Ty NF cmp env block np p s params holes rd data Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ()) (hwf : EnvWF env) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) := by
  have declared : ∀ ms ∈ p.members, MemberDeclaredWF env ms := by
    intro ms hms
    exact Or.inl (readBlock_declared read ms hms)
  have formerWF := (direct_block_inds_wf hwf declared (cert.pass.formers.run typed (blockIsRec p))).1
  exact checkDecl_of_walked_typed_envWF typed normal sound cert read pins formerWF


end Own


end VLean.FamilySoundness.NestedWalkedTypedBlock
