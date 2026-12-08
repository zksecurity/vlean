import Proof.Families.NestedRelaxedLeaves
import Proof.Families.NestedRelaxedStagedTypes
import Proof.Families.NestedRelaxedConstantGuards
import Proof.Families.NestedSpecializedSources
import Proof.Families.NestedLaterStageRigid
import Proof.Families.NestedDefinitionHeads

/-!
# The fixed bundles' leaf agreements, from the prefix history and the staged environments

`NestedRelaxedLeaves.LeafAgreement source stage ps view r n target` bundles the environment facts that
derive every leaf of one stage bundle: the global names, the lookups of the view in the target, the
specialized definition lookups, the `Nat.zero` guard and the stage's formers. This module discharges it
for the fixed bundles of the relaxed certificate at the actual staged environments of the history:

* `agreement_before`: the preceding bundle at the prefix environment `s.env`;
* `agreement_former`: the former bundle at the former environment;
* `agreement_ctor`: the constructor bundles (`ctorRowBundle`, `ctorRecBundle`, same stage and view) at the
  constructors' environment;
* `agreement_generated_bare` and `agreement_generated_rules`: the rules bundle (and the stream bundle,
  which is the same bundle) at the rule-less generated recursors' environment `classFeR` and at the
  environment `consBlockRecsT` with the generated rules.

Everything is derived from the prefix history model (`s`, `Admits`, the suffix and `seen` facts) and the
relaxed certificate: the global names are `hr`; the lookups are `NestedRelaxedStagedTypes`; the definition
lookups are `NestedSpecializedSources` across the environment's `Keeps` and the view's extension by
type-only entries; the stage's formers are `NestedStageRigid`/`NestedLaterStageRigid`, at the preceding
bundle by the old-former branch alone. The vacancy of the block's names comes from the certificate's
freshness and `vacant_of_historyNames`; the name apartness of each push from the certificate's
distinct indices. The `Keeps`, `Pushed` and former-kind facts of the staged environments are proved here.

No Spec field and no checker-run callback is added.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedInertBridge VLean.FamilySoundness.NestedFormerNames
  VLean.FamilySoundness.NestedSourceAvoid VLean.FamilySoundness.NestedStagedInert
  VLean.FamilySoundness.NestedStageRigid VLean.FamilySoundness.NestedStagedTypes
  VLean.FamilySoundness.NestedLaterStageRigid VLean.FamilySoundness.NestedRelaxedStagedTypes
  VLean.FamilySoundness.NestedRelaxedLeaves VLean.FamilySoundness.NestedSpecializedSources
  VLean.FamilySoundness.NestedPublicNormalizationBridge
open VLean.FamilySoundness.NestedRelaxedConstantGuards (relaxed_idx_disjoint_FC relaxed_idx_disjoint_FCR)
open VLean.Core.Families.Nested.PublicCheck (indexNames formals recursorFormals)
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralPass (formerEnv)
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups)

/-- The naming of the history. -/
abbrev HN (xs : List Declaration) (base : ConLeche.Env) : Names :=
  historyNames xs (base.consts.map (·.name))

/-! ## The former kind of the staged environments -/

theorem inds_find_ind (p₁ : ConLeche.BlockShape) (isRec : Bool) :
    ∀ (cvs : List ConLeche.ConstantVal) (i : Nat) (env : ConLeche.Env), (cvs.map (·.name)).Nodup →
      ∀ cv ∈ cvs, ∃ caps,
        (ConLeche.consBlockInds p₁ isRec cvs i env).find? cv.name = some (.indInfo cv caps)
  | [], _, _, _, cv, h => nomatch h
  | c0 :: cvs, i, env, nd, cv, hcv => by
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hcv with rfl | hmem
    · refine ⟨ConLeche.blockCapsAt p₁ i isRec, ?_⟩
      have hp := pushed_inds p₁ isRec cvs (i + 1)
        ⟨.indInfo cv (ConLeche.blockCapsAt p₁ i isRec) :: env.consts, env.tables⟩
      show (ConLeche.consBlockInds p₁ isRec cvs (i + 1) _).find? cv.name = _
      rw [hp.old (fun cv' h' e => nd.1 (by rw [← e]; exact List.mem_map_of_mem h'))]
      unfold ConLeche.Env.find?
      exact List.find?_cons_of_pos (by simp [ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal])
    · exact inds_find_ind p₁ isRec cvs (i + 1) _ nd.2 cv hmem

section Block
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List Declaration} {Γ₀ before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base)

include full in
/-- The history naming is injective. -/
theorem hn_inj : ∀ i j, (HN xs base).constant i = (HN xs base).constant j → i = j :=
  fun _ _ h => historyNamesInjective full _ h

include cert full seen in
/-- **The block's names are vacant in the prefix environment.** -/
theorem block_vacant : ∀ c ∈ p.constants, s.env.find? ((HN xs base).constant c.index) = none :=
  VLean.FamilySoundness.NestedConstantGuards.vacant_of_historyNames full seen s (fun c hc => (cert.fresh.2 c hc).2)

include cert full seen in
/-- **A push of block-named constants keeps the prefix lookups.** -/
theorem keeps_of_pushed {T : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    (pushed : Pushed T s.env cvs)
    (hnames : ∀ cv ∈ cvs, ∃ c ∈ p.constants, cv.name = (HN xs base).constant c.index) :
    Keeps s.env T :=
  pushed_keeps pushed (fun _ _ h => h) (by
    intro k ci hk cv hcv e
    obtain ⟨c, hc, hn⟩ := hnames cv hcv
    have := block_vacant cert full seen base s c hc
    rw [← hn, e] at this
    rw [this] at hk
    cases hk)

theorem fcv_names : ∀ cv ∈ FCV (HN xs base) p, ∃ c ∈ p.constants, cv.name = (HN xs base).constant c.index := by
  intro cv hcv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcv
  exact ⟨c, Fc_mem hc, rfl⟩

theorem ccv_names : ∀ cv ∈ CCV (HN xs base) p, ∃ c ∈ p.constants, cv.name = (HN xs base).constant c.index := by
  intro cv hcv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcv
  exact ⟨c, Cc_mem hc, rfl⟩

theorem fccv_names : ∀ cv ∈ FCV (HN xs base) p ++ CCV (HN xs base) p,
    ∃ c ∈ p.constants, cv.name = (HN xs base).constant c.index := by
  intro cv hcv
  rcases List.mem_append.mp hcv with h | h
  · exact fcv_names base cv h
  · exact ccv_names base cv h

/-- The former of a member is a constant of the former list, at its history name. -/
theorem member_former_fcv (m : Member) (hm : m ∈ p.original.members) :
    ∃ cv ∈ FCV (HN xs base) p, cv.name = (HN xs base).constant m.former.index := by
  have mem : m.former ∈ p.original.formers.map (·.constant) := by
    rw [formers_const]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
  exact ⟨m.former.translate (HN xs base) (familyFormals p.original.numUniverses),
    List.mem_map.mpr ⟨m.former, mem, rfl⟩, rfl⟩

include cert full in
/-- **The block's formers are stored as inductive records in the former environment.** -/
theorem former_kinds (sort : ConLeche.Level) (isRec : Bool) :
    ∀ m ∈ p.original.members, ∃ cv caps,
      (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort isRec).find?
        ((HN xs base).constant m.former.index) = some (.indInfo cv caps) := by
  intro m hm
  obtain ⟨cv, hcv, hname⟩ := member_former_fcv (xs := xs) base m hm
  have nd := (relaxed_names_nodup_prefix cert (HN xs base) (hn_inj full base)).2
  have mem : cv ∈ (shapeAt (HN xs base) p w.sort).members.map (·.declared) := by
    rw [declared_eq]; exact hcv
  have nd' : (((shapeAt (HN xs base) p w.sort).members.map (·.declared)).map (·.name)).Nodup := by
    rw [declared_eq]; exact nd
  obtain ⟨caps, hit⟩ := inds_find_ind ((shapeAt (HN xs base) p w.sort).withSort sort) isRec _ 0 s.env nd' cv mem
  exact ⟨cv, caps, by rw [← hname]; exact hit⟩


/-! ## The staged pushes -/

include cert full seen in
theorem keeps_former (sort : ConLeche.Level) (isRec : Bool) :
    Keeps s.env (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort isRec) :=
  keeps_of_pushed cert full seen base s (former_pushed (HN xs base) s (w := w.toWitness) sort isRec)
    (fcv_names base)

include cert full seen in
theorem keeps_ctor (sort : ConLeche.Level) :
    Keeps s.env (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort) :=
  keeps_of_pushed cert full seen base s (ctor_pushed (HN xs base) s (w := w.toWitness) sort)
    (fccv_names base)

/-- The constructors' push over the former environment. -/
theorem ctor_pushed_former (sort : ConLeche.Level) :
    Pushed (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort)
      (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort
        (ConLeche.blockIsRec (shapeAt (HN xs base) p w.sort)))
      (CCV (HN xs base) p) := by
  have h := pushed_ctors ((shapeAt (HN xs base) p w.sort).withSort sort).nP
    ((shapeAt (HN xs base) p w.sort).withSort sort).ctorGroups
    (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort
      (ConLeche.blockIsRec (shapeAt (HN xs base) p w.sort)))
  rw [show ((shapeAt (HN xs base) p w.sort).withSort sort).ctorGroups =
    (shapeAt (HN xs base) p w.sort).ctorGroups from rfl, ctorGroups_eq] at h
  exact h

include cert full in
/-- **The block's formers are stored as inductive records in the constructors' environment.** -/
theorem ctor_kinds (sort : ConLeche.Level) :
    ∀ m ∈ p.original.members, ∃ cv caps,
      (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort).find?
        ((HN xs base).constant m.former.index) = some (.indInfo cv caps) := by
  intro m hm
  obtain ⟨cv0, hcv0, hname⟩ := member_former_fcv (xs := xs) base m hm
  obtain ⟨cv, caps, hit⟩ := former_kinds cert full base s sort (ConLeche.blockIsRec (shapeAt (HN xs base) p w.sort)) m hm
  have names := pushed_formers (ctor_pushed_former base s (w := w) sort)
    (names := p.original.members.map fun m => (HN xs base).constant m.former.index)
    (fun k hk => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hk
      exact former_kinds cert full base s sort _ m' hm')
    (fun k hk cv hcv => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hk
      obtain ⟨cv0', hcv0', hname'⟩ := member_former_fcv (xs := xs) base m' hm'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcv
      intro e
      exact relaxed_idx_disjoint_FC cert (HN xs base) (hn_inj full base) c hc cv0' hcv0'
        (by rw [hname']; exact e.symm))
  exact names _ (List.mem_map_of_mem hm)

/-! ## The stage formers -/

include full suffix previous in
theorem formers_before {ps : List ConLeche.Name} (ready : s.NestedReady) :
    StageFormers before s.env (declarationNames (HN xs base) ps) := by
  intro i arity template provider typed ind
  obtain ⟨cv, caps, hit⟩ := isInd_stored s ready previous ind
  obtain ⟨b, o, m, hm, rfl⟩ := isInd_origin previous ind
  exact ⟨⟨cv, caps, hit⟩, formerName_not_natOp full suffix previous base ind,
    formerHead_ne_natZero (formerHead_cases full (origin_suffix suffix o) hm base)⟩


include cert full suffix previous seen in
theorem formers_former (ready : s.NestedReady) (sort : ConLeche.Level) (isRec : Bool)
    (ps : List ConLeche.Name) :
    StageFormers (PublicCheck.formerStage before p roles)
      (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort isRec) (declarationNames (HN xs base) ps) :=
  stageFormers_history full suffix previous seen base s ready (keeps_former cert full seen base s sort isRec)
    (former_kinds cert full base s sort isRec) roles ps

include cert full suffix previous seen in
theorem formers_ctor (ready : s.NestedReady) (sort : ConLeche.Level) (ps : List ConLeche.Name) :
    StageFormers (PublicCheck.ctorStage before p roles)
      (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort) (declarationNames (HN xs base) ps) :=
  stageFormers_ctorStage full suffix previous seen base s ready roles ps
    (keeps_ctor cert full seen base s sort) (ctor_kinds cert full base s sort)

/-! ## The stage axioms -/

include full suffix previous in
theorem axioms_before {ps : List ConLeche.Name} :
    StageAxioms before s.env (declarationNames (HN xs base) ps) :=
  stageAxioms_of_keep full suffix previous base s (fun _ _ h => h) ps (fun _ k => k)

include cert full suffix previous seen in
theorem axioms_former (sort : ConLeche.Level) (isRec : Bool) (ps : List ConLeche.Name) :
    StageAxioms (PublicCheck.formerStage before p roles)
      (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort isRec) (declarationNames (HN xs base) ps) :=
  stageAxioms_of_keep full suffix previous base s (keeps_former cert full seen base s sort isRec) ps
    (fun _ k => kind_formerStage k)

include cert full suffix previous seen in
theorem axioms_ctor (sort : ConLeche.Level) (ps : List ConLeche.Name) :
    StageAxioms (PublicCheck.ctorStage before p roles)
      (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort) (declarationNames (HN xs base) ps) :=
  stageAxioms_of_keep full suffix previous base s (keeps_ctor cert full seen base s sort) ps
    (fun _ k => kind_ctorStage k)

/-! ## Pushes of recursor-named constants -/

include cert full seen in
theorem apart_kept_gen {cvs : List ConLeche.ConstantVal}
    (hRc : ∀ cv ∈ cvs, ∃ c ∈ Rc p, cv.name = (HN xs base).constant c.index) :
    ∀ k ci, s.env.find? k = some ci → ∀ cv ∈ cvs, cv.name ≠ k := by
  intro k ci hk cv hcv e
  obtain ⟨c, hc, hn⟩ := hRc cv hcv
  have := block_vacant cert full seen base s c (Rc_mem hc)
  rw [← hn, e] at this
  rw [this] at hk
  cases hk

include cert full in
theorem apart_new_gen {cvs : List ConLeche.ConstantVal}
    (hRc : ∀ cv ∈ cvs, ∃ c ∈ Rc p, cv.name = (HN xs base).constant c.index) :
    ∀ m ∈ p.original.members, ∀ cv ∈ cvs, cv.name ≠ (HN xs base).constant m.former.index := by
  intro m hm cv hcv e
  obtain ⟨c, hc, hn⟩ := hRc cv hcv
  obtain ⟨cv0, hcv0, hname⟩ := member_former_fcv (xs := xs) base m hm
  exact relaxed_idx_disjoint_FCR cert (HN xs base) (hn_inj full base) c hc cv0
    (List.mem_append_left _ hcv0) (hname.trans (e.symm.trans hn))

theorem bare_pushed (sort : ConLeche.Level) (Ms : List ConLeche.TargetMajor) (recCls : List Nat)
    (cvGs : List ConLeche.ConstantVal) (hlen : cvGs.length ≤ recCls.length) :
    Pushed (ConLeche.classFeR ((shapeAt (HN xs base) p w.sort).withSort sort) Ms cvGs recCls
      (ConLeche.mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))).env
      (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort) cvGs := by
  have h3 := pushed_recs ((shapeAt (HN xs base) p w.sort).withSort sort)
    ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)) 0
    (ConLeche.mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))
  have e : ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)).map (·.1) = cvGs := by
    rw [List.map_map]
    have : (cvGs.zip recCls).map Prod.fst = cvGs := List.map_fst_zip hlen
    simpa [Function.comp_def] using this
  rw [e] at h3
  exact h3

include cert full suffix previous seen in
theorem formers_bare (ready : s.NestedReady) (sort : ConLeche.Level) (Ms : List ConLeche.TargetMajor)
    (recCls : List Nat) {cvGs : List ConLeche.ConstantVal}
    (hRc : ∀ cv ∈ cvGs, ∃ c ∈ Rc p, cv.name = (HN xs base).constant c.index) (ps : List ConLeche.Name) :
    StageFormers (PublicCheck.ruleStage before p roles)
      (ConLeche.classFeR ((shapeAt (HN xs base) p w.sort).withSort sort) Ms cvGs recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))).env
      (declarationNames (HN xs base) ps) :=
  stageFormers_bareEnv full suffix previous seen base s ready ps
    ((shapeAt (HN xs base) p w.sort).withSort sort) 0
    ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx))
    (keeps_ctor cert full seen base s sort) (ctor_kinds cert full base s sort)
    (fun k ci hk x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact apart_kept_gen cert full seen base s hRc k ci hk y.1 (List.of_mem_zip hy).1)
    (fun m hm x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact apart_new_gen cert full base hRc m hm y.1 (List.of_mem_zip hy).1)
    (fun _ h => isInd_ruleStage h)

include cert full suffix previous seen in
theorem formers_rules (ready : s.NestedReady) (sort : ConLeche.Level)
    (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (hRc : ∀ g ∈ L, ∃ c ∈ Rc p, g.1.name = (HN xs base).constant c.index) (ps : List ConLeche.Name) :
    StageFormers (PublicCheck.ruleStage before p roles)
      (ConLeche.consBlockRecsT ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
        (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort)) (declarationNames (HN xs base) ps) :=
  stageFormers_generatedEnv full suffix previous seen base s ready ps
    ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
    (keeps_ctor cert full seen base s sort) (ctor_kinds cert full base s sort)
    (fun k ci hk g hg =>
      apart_kept_gen cert full seen base s (cvs := L.map (·.1))
        (fun cv hcv => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv; exact hRc g hg) k ci hk g.1
        (List.mem_map_of_mem hg))
    (fun m hm g hg =>
      apart_new_gen cert full base (cvs := L.map (·.1))
        (fun cv hcv => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv; exact hRc g hg) m hm g.1
        (List.mem_map_of_mem hg))
    (fun _ h => isInd_ruleStage h)


include cert full suffix previous seen in
theorem axioms_bare (sort : ConLeche.Level) (Ms : List ConLeche.TargetMajor)
    (recCls : List Nat) {cvGs : List ConLeche.ConstantVal}
    (hRc : ∀ cv ∈ cvGs, ∃ c ∈ Rc p, cv.name = (HN xs base).constant c.index) (ps : List ConLeche.Name) :
    StageAxioms (PublicCheck.ruleStage before p roles)
      (ConLeche.classFeR ((shapeAt (HN xs base) p w.sort).withSort sort) Ms cvGs recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))).env
      (declarationNames (HN xs base) ps) :=
  stageAxioms_bareEnv full suffix previous base s
    ((shapeAt (HN xs base) p w.sort).withSort sort) 0
    ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx))
    (keeps_ctor cert full seen base s sort)
    (fun k ci hk x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact apart_kept_gen cert full seen base s hRc k ci hk y.1 (List.of_mem_zip hy).1)
    ps (fun _ k => kind_ruleStage k)

include cert full suffix previous seen in
theorem axioms_rules (sort : ConLeche.Level)
    (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (hRc : ∀ g ∈ L, ∃ c ∈ Rc p, g.1.name = (HN xs base).constant c.index) (ps : List ConLeche.Name) :
    StageAxioms (PublicCheck.ruleStage before p roles)
      (ConLeche.consBlockRecsT ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
        (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort)) (declarationNames (HN xs base) ps) :=
  stageAxioms_generatedEnv full suffix previous base s
    ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
    (keeps_ctor cert full seen base s sort)
    (fun k ci hk g hg =>
      apart_kept_gen cert full seen base s (cvs := L.map (·.1))
        (fun cv hcv => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv; exact hRc g hg) k ci hk g.1
        (List.mem_map_of_mem hg))
    ps (fun _ k => kind_ruleStage k)

/-! ## Definition lookups -/

theorem specializedDefs_sub {r : ConLeche.Name → ConLeche.Name} {view view0 target : ConLeche.Env}
    (h : ∀ (C : ConLeche.Name) (cv : ConLeche.ConstantVal) (v : ConLeche.Expr)
      (hint : ConLeche.ReducibilityHint), view.find? C = some (.defnInfo cv v hint) →
        view0.find? C = some (.defnInfo cv v hint))
    (sd : SpecializedDefs r view0 target) : SpecializedDefs r view target :=
  fun C cv v hint found => sd C cv v hint (h C cv v hint found)

theorem generatedView_find_defn {view : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    {N : ConLeche.Name} {cv : ConLeche.ConstantVal} {v : ConLeche.Expr}
    {hint : ConLeche.ReducibilityHint}
    (h : (PublicCheck.generatedView view cvs).find? N = some (.defnInfo cv v hint)) :
    view.find? N = some (.defnInfo cv v hint) := by
  change (view.consts ++ cvs.map ConLeche.ConstantInfo.thmInfo).find? (fun x => x.name == N) = some _ at h
  rw [List.find?_append] at h
  cases old : view.consts.find? (fun x => x.name == N) with
  | some oldci =>
    rw [old] at h
    have same : oldci = .defnInfo cv v hint := Option.some.inj h
    subst same
    exact old
  | none =>
    rw [old] at h
    simp only [Option.none_or] at h
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨c, _, hc⟩ := List.mem_map.mp mem
    cases hc

include full suffix previous in
theorem notZero_src (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) :
    ∀ (c : ConLeche.Name) (cv : ConLeche.ConstantVal) (value : ConLeche.Expr)
      (hint : ConLeche.ReducibilityHint), src.environment.find? c = some (.defnInfo cv value hint) →
      r c ≠ ConLeche.natZeroName :=
  fun _ _ _ _ found =>
    (VLean.FamilySoundness.NestedDefinitionHeads.source_valueHeadSafe full suffix previous src base r hr
      found).2

include full suffix previous in
theorem defs_before (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) :
    SpecializedDefs r src.environment s.env :=
  sources_specializedDefs_history full suffix previous src base s.agreements.environment r hr

/-! ## The bundles' agreements -/

include full suffix previous in
/-- **The preceding bundle** at the prefix environment: the formers are the history's old formers. -/
theorem agreement_before (ready : s.NestedReady) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (ps : List ConLeche.Name) :
    LeafAgreement before.1 before ps src.environment r (HN xs base) s.env where
  names := hr
  types := relaxed_beforeView_lookups (HN xs base) s r hr
  definitions := defs_before full suffix previous base s r hr
  notZero := notZero_src full suffix previous base r hr
  formers := formers_before full suffix previous base s ready
  axioms := axioms_before full suffix previous base s

include cert full suffix previous seen in
/-- **The former bundle** at the former environment. -/
theorem agreement_former (ready : s.NestedReady) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (sort : ConLeche.Level)
    (isRec : Bool) (ps : List ConLeche.Name) :
    LeafAgreement before.1 (PublicCheck.formerStage before p roles) ps (PublicCheck.formerView src p) r
      (HN xs base) (formerEnv s.env (shapeAt (HN xs base) p w.sort) sort isRec) where
  names := hr
  types := relaxed_formerView_lookups cert (HN xs base) (hn_inj full base) s r hr sort isRec
  definitions := specializedDefs_sub (fun _ _ _ _ h => extendView_find_defn h)
    (specializedDefs_keeps (defs_before full suffix previous base s r hr)
      (keeps_former cert full seen base s sort isRec))
  notZero := fun _ _ _ _ h => notZero_src full suffix previous base r hr _ _ _ _ (extendView_find_defn h)
  formers := formers_former cert full suffix previous seen base s ready sort isRec ps
  axioms := axioms_former cert full suffix previous seen base s sort isRec ps

include cert full suffix previous seen in
/-- **The constructor bundles** (`ctorRowBundle` and `ctorRecBundle`, one stage and one view) at the
constructors' environment. -/
theorem agreement_ctor (ready : s.NestedReady) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (sort : ConLeche.Level)
    (ps : List ConLeche.Name) :
    LeafAgreement before.1 (PublicCheck.ctorStage before p roles) ps (PublicCheck.ctorView src p) r
      (HN xs base) (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort) where
  names := hr
  types := relaxed_ctorView_lookups cert (HN xs base) (hn_inj full base) s r hr sort
  definitions := specializedDefs_sub (fun _ _ _ _ h => extendView_find_defn h)
    (specializedDefs_keeps (defs_before full suffix previous base s r hr)
      (keeps_ctor cert full seen base s sort))
  notZero := fun _ _ _ _ h => notZero_src full suffix previous base r hr _ _ _ _ (extendView_find_defn h)
  formers := formers_ctor cert full suffix previous seen base s ready sort ps
  axioms := axioms_ctor cert full suffix previous seen base s sort ps


/-! ## The generated bundles -/

include cert in
theorem generated_recs_length (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) :
    (shapeAt (HN xs base) p w.sort).recs.length = w.gtys.length := by
  have hshape : VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape r
      (PublicCheck.shape p w.sort) = shapeAt (HN xs base) p w.sort :=
    VLean.FamilySoundness.NestedPublicShape.shapeAt_rename p (HN xs base) w.sort r hr
  rw [← hshape]
  simpa [VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape] using cert.generatedLengths.1.symm

include cert in
theorem generatedConsts_length (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (recCls : List Nat)
    (hrc : recCls.length = (shapeAt (HN xs base) p w.sort).recs.length) :
    (PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs
      (w.gtys.map (VLean.TermAdmission.PublicRename.renameExpr r id))).length ≤ recCls.length := by
  have hs := generated_recs_length cert base r hr
  simp [PublicCheck.generatedConsts, hrc, hs]

include cert full suffix previous seen in
/-- **The rules bundle** (and the stream bundle, which is the same bundle) at the rule-less
generated recursors' environment `classFeR`, built from the computed generated constants. -/
theorem agreement_generated_bare (ready : s.NestedReady) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (sort : ConLeche.Level)
    (Ms : List ConLeche.TargetMajor) (recCls : List Nat)
    (hrc : recCls.length = (shapeAt (HN xs base) p w.sort).recs.length) :
    LeafAgreement before.1 (PublicCheck.ruleStage before p roles) (recursorFormals p.original)
      (PublicCheck.generatedView (PublicCheck.ctorView src p)
        (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys)) r (HN xs base)
      (ConLeche.classFeR ((shapeAt (HN xs base) p w.sort).withSort sort) Ms
        (PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs
          (w.gtys.map (VLean.TermAdmission.PublicRename.renameExpr r id))) recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))).env where
  names := hr
  types := generatedView_lookups_bare cert (HN xs base) (hn_inj full base) s r hr sort Ms recCls hrc
    cert.generatedLengths.1.symm
  definitions := specializedDefs_sub
    (fun _ _ _ _ h => extendView_find_defn (generatedView_find_defn h))
    (specializedDefs_keeps (defs_before full suffix previous base s r hr)
      (keeps_of_pushed cert full seen base s
        ((bare_pushed base s sort Ms recCls _ (generatedConsts_length cert base r hr recCls hrc)).trans
          (ctor_pushed (HN xs base) s (w := w.toWitness) sort))
        (by
          intro cv hcv
          rcases List.mem_append.mp hcv with h | h
          · obtain ⟨c, hc, e⟩ := generated_names (HN xs base) w.sort _ cv h
            exact ⟨c, Rc_mem hc, e⟩
          · exact fccv_names base cv h)))
  notZero := fun _ _ _ _ h => notZero_src full suffix previous base r hr _ _ _ _
    (extendView_find_defn (generatedView_find_defn h))
  axioms := axioms_bare cert full suffix previous seen base s sort Ms recCls
    (generated_names (HN xs base) w.sort _) (recursorFormals p.original)
  formers := formers_bare cert full suffix previous seen base s ready sort Ms recCls
    (generated_names (HN xs base) w.sort _) (recursorFormals p.original)

include cert full suffix previous seen in
/-- **The rules bundle** at the environment `consBlockRecsT` with the generated rules, whose
constants are the same. -/
theorem agreement_generated_rules (ready : s.NestedReady) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i) (sort : ConLeche.Level)
    (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (hL : L.map (·.1) = PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs
      (w.gtys.map (VLean.TermAdmission.PublicRename.renameExpr r id))) :
    LeafAgreement before.1 (PublicCheck.ruleStage before p roles) (recursorFormals p.original)
      (PublicCheck.generatedView (PublicCheck.ctorView src p)
        (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys)) r (HN xs base)
      (ConLeche.consBlockRecsT ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
        (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort)) where
  names := hr
  types := generatedView_lookups_rules cert (HN xs base) (hn_inj full base) s r hr sort L hL
    cert.generatedLengths.1.symm
  definitions := specializedDefs_sub
    (fun _ _ _ _ h => extendView_find_defn (generatedView_find_defn h))
    (specializedDefs_keeps (defs_before full suffix previous base s r hr)
      (keeps_of_pushed cert full seen base s
        ((by rw [← hL]; exact VLean.FamilySoundness.NestedRelaxedStagedTypes.pushed_recsT _ L 0 _ :
            Pushed (ConLeche.consBlockRecsT ((shapeAt (HN xs base) p w.sort).withSort sort) 0 L
              (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))
              (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort)
              (PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs
                (w.gtys.map (VLean.TermAdmission.PublicRename.renameExpr r id)))).trans
          (ctor_pushed (HN xs base) s (w := w.toWitness) sort))
        (by
          intro cv hcv
          rcases List.mem_append.mp hcv with h | h
          · obtain ⟨c, hc, e⟩ := generated_names (HN xs base) w.sort _ cv h
            exact ⟨c, Rc_mem hc, e⟩
          · exact fccv_names base cv h)))
  notZero := fun _ _ _ _ h => notZero_src full suffix previous base r hr _ _ _ _
    (extendView_find_defn (generatedView_find_defn h))
  axioms := axioms_rules cert full suffix previous seen base s sort L
    (fun g hg => generated_names (HN xs base) w.sort _ g.1 (by rw [← hL]; exact List.mem_map_of_mem hg))
    (recursorFormals p.original)
  formers := formers_rules cert full suffix previous seen base s ready sort L
    (fun g hg => generated_names (HN xs base) w.sort _ g.1 (by rw [← hL]; exact List.mem_map_of_mem hg))
    (recursorFormals p.original)

end Block

end VLean.FamilySoundness.NestedRelaxedBundleAgreements
