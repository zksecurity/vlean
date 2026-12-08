import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedStagedTypes
import Proof.Families.NestedRelaxedMetadata
import Proof.CoreSoundness.RuleObservations

/-!
# The relaxed certificate's stage views read the actual stage environments

`NestedStagedTypes` shows that the finite views `formerView` and `ctorView` are renamed lookups into
the environments the checker holds at the former and constructor stages. Its proofs read only the
freshness and the stored-term bounds of the certificate, the layout metadata that
`RelaxedCertificate` has verbatim. This module runs them against `RelaxedCertificate`
(`relaxed_formerView_lookups`, `relaxed_ctorView_lookups`; no typed certificate is built).

The relaxed rule stage reads the *computed* generated recursor types, not the published stream
types: `generatedView (ctorView src p) (generatedConsts recs w.gtys)` appends type-only entries.

* `generatedView_lookups`: the generic extension. Lookups of the old view into the target `T3`,
  and `T3` a push of the renamed constant values with distinct names, give lookups of the extended view
  into `T3`: each appended constant is found at its renamed name with the renamed value, so its
  specialized type is the renamed one. This is not a `SourceView` of the generated stage, which does
  not hold in general (a generated type is not a raw `constType`).
* `generatedConsts_rename`: the generated constants at the renamed shape and the renamed computed
  types are the renamed generated constants.
* `relaxed_ctorView_lookups_pushed`: the constructor view's lookups survive a push of constants
  named as recursors, by freshness of the recursor indices.
* `generatedView_lookups_bare` and `generatedView_lookups_rules`: the concrete targets, the
  rule-less environment `classFeR` over the constructor environment and the environment
  `consBlockRecsT` with rules, both over the generated constants (the rules do not change the
  constants).

The computed types are never read as raw `constType`s.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedStagedTypes
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Families.Nested.PublicCheck (indexNames formals extendView typedEntry recursorFormals
  Syntax formerView ctorView ruleView)
open VLean.FamilySoundness.NestedSourceView
open VLean.Core.Admission VLean.TermAdmission
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups)
open VLean.FamilySoundness.NestedStagedTypes
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralPass (formerEnv)
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)

section Stages
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)

include cert inj in
theorem relaxed_names_nodup : (((FCV n p ++ CCV n p) ++ RCV n p).map (·.name)).Nodup := by
  have idx := cert.fresh.1
  rw [constants_split] at idx
  have idx' : (((Fc p ++ Cc p) ++ Rc p).map (·.index)).Nodup := idx
  have : (((FCV n p ++ CCV n p) ++ RCV n p).map (·.name)) =
      (((Fc p ++ Cc p) ++ Rc p).map (·.index)).map n.constant := by
    simp [FCV, CCV, RCV, Fc, Cc, Rc, Constant.translate, List.map_append, List.map_map,
      Function.comp_def]
  rw [this]
  exact List.Pairwise.map n.constant (fun a b hab e => hab (inj _ _ e)) idx'

include cert inj in
theorem relaxed_apart_old : ∀ c arity q t, before.1.constType c arity t q → ∀ x ∈ p.constants,
    n.constant x.index ≠ n.constant c := by
  intro c arity q t h x hx e
  obtain ⟨-, fresh⟩ := cert.fresh
  have := inj _ _ e
  obtain ⟨-, none⟩ := fresh x hx
  exact none arity t q (this ▸ h)

include cert inj in
theorem relaxed_names_nodup_prefix :
    (((FCV n p ++ CCV n p)).map (·.name)).Nodup ∧ ((FCV n p).map (·.name)).Nodup := by
  have h := relaxed_names_nodup cert n inj
  simp only [List.map_append] at h
  have h1 := (List.nodup_append.mp h).1
  refine ⟨by simpa only [List.map_append] using h1, (List.nodup_append.mp h1).1⟩

include cert inj in
theorem relaxed_formerView_pushed_stage {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (T : ConLeche.Env)
    (pushed : Pushed T s.env (FCV n p)) :
    InstRenamedLookups r (PublicCheck.formerView src p) T := by
  have old : TypeLookup n before.1 s.env := fun c ar q t h => s.agreements.environment.typeLookup c ar q t h
  have step := stage_step (n := n) (E0 := before.1) (view0 := src.environment)
    (VLean.FamilySoundness.NestedSourcesBridge.sources_sourceView src) old pushed
    (relaxed_names_nodup_prefix cert n inj).2 (formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _) (Fc p)
    (fun c hc => ⟨c.translate n (familyFormals p.original.numUniverses),
      List.mem_map.mpr ⟨c, hc, rfl⟩, rfl, rfl, rfl⟩)
    (by
      intro c ar q t h cv hcv
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact relaxed_apart_old cert n inj c ar q t h c' (Fc_mem hc'))
    (by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact (cert.bounds.1 e (List.mem_append_left _ he)))
  exact instRenamedLookups_of_typeLookup step.1 step.2 r hr

include cert inj in
theorem relaxed_ctorStage_step {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (T : ConLeche.Env)
    (pushed : Pushed T s.env (FCV n p ++ CCV n p)) :
    SourceView (stageEnv before.1 (formals p.original.numUniverses) (Fc p ++ Cc p)) indexNames
      (PublicCheck.ctorView src p) ∧
    TypeLookup n (stageEnv before.1 (formals p.original.numUniverses) (Fc p ++ Cc p)) T := by
  have old : TypeLookup n before.1 s.env := fun c ar q t h => s.agreements.environment.typeLookup c ar q t h
  have view : PublicCheck.ctorView src p =
      extendView src.environment (formals p.original.numUniverses) (Fc p ++ Cc p) := by
    simp [PublicCheck.ctorView, Fc, Cc, List.map_append]
  rw [view]
  refine stage_step (n := n) (E0 := before.1) (view0 := src.environment)
    (VLean.FamilySoundness.NestedSourcesBridge.sources_sourceView src) old pushed
    (relaxed_names_nodup_prefix cert n inj).1 (formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _) (Fc p ++ Cc p)
    (fun c hc => ?_) ?_ ?_
  · refine ⟨c.translate n (familyFormals p.original.numUniverses), ?_, rfl, rfl, rfl⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro c ar q t h cv hcv
    rcases List.mem_append.mp hcv with hcv | hcv
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact relaxed_apart_old cert n inj c ar q t h c' (Fc_mem hc')
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact relaxed_apart_old cert n inj c ar q t h c' (Cc_mem hc')
  · intro c hc
    rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact cert.bounds.1 e (List.mem_append_left _ he)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact cert.bounds.1 e (List.mem_append_right _ he)

include cert inj in
theorem relaxed_ctorView_pushed_stage {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (T : ConLeche.Env)
    (pushed : Pushed T s.env (FCV n p ++ CCV n p)) :
    InstRenamedLookups r (PublicCheck.ctorView src p) T :=
  let step := relaxed_ctorStage_step cert n inj s T pushed
  instRenamedLookups_of_typeLookup step.1 step.2 r hr

end Stages

section Concrete
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = n.constant i)

include cert inj hr in
/-- **The former view reads the types of the former stage's environment.** -/
theorem relaxed_formerView_lookups (sort : ConLeche.Level) (isRec : Bool) :
    InstRenamedLookups r (PublicCheck.formerView src p)
      (formerEnv s.env (shapeAt n p w.sort) sort isRec) :=
  relaxed_formerView_pushed_stage cert n inj s r hr _ (former_pushed n s (w := w.toWitness) sort isRec)

include cert inj hr in
/-- **The constructor view reads the types of the constructors' environment.** -/
theorem relaxed_ctorView_lookups (sort : ConLeche.Level) :
    InstRenamedLookups r (PublicCheck.ctorView src p) (ctorEnv s.env (shapeAt n p w.sort) sort) :=
  relaxed_ctorView_pushed_stage cert n inj s r hr _ (ctor_pushed n s (w := w.toWitness) sort)


end Concrete

/-! ## The generated constants -/

open VLean.FamilySoundness.NestedPublicRowsRename (renameBlockShape)
open VLean.TermAdmission.PublicRename (renameExpr renameConstantVal)
open VLean.FamilySoundness.NestedLiteralRename (renameExpr_instantiateLevelParams)

/-- **The extension lemma.** Lookups of the old view into `T3`, and `T3` a push of the renamed constant
values with distinct names, give lookups of the view extended by the type-only entries into `T3`. -/
theorem generatedView_lookups {r : ConLeche.Name → ConLeche.Name} {view0 T2 T3 : ConLeche.Env}
    {cvs : List ConLeche.ConstantVal} (old : InstRenamedLookups r view0 T3)
    (pushed : Pushed T3 T2 (cvs.map (renameConstantVal r id)))
    (nd : ((cvs.map (renameConstantVal r id)).map (·.name)).Nodup) :
    InstRenamedLookups r (PublicCheck.generatedView view0 cvs) T3 := by
  intro k ci hfind
  unfold PublicCheck.generatedView at hfind
  unfold ConLeche.Env.find? at hfind
  rw [List.find?_append] at hfind
  cases h0 : view0.consts.find? (·.name == k) with
  | some ci0 =>
    rw [h0] at hfind
    simp only [Option.some_or, Option.some.injEq] at hfind
    subst hfind
    exact old k ci0 h0
  | none =>
    rw [h0] at hfind
    simp only [Option.none_or] at hfind
    have mem := List.mem_of_find?_eq_some hfind
    have key := List.find?_some hfind
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp mem
    simp only [ConLeche.ConstantInfo.name, beq_iff_eq] at key
    subst key
    obtain ⟨ci', hit, eq⟩ := pushed.new nd (List.mem_map_of_mem hcv)
    refine ⟨ci', hit, ?_, ?_⟩
    · rw [eq]; simp [renameConstantVal, ConLeche.ConstantInfo.toConstantVal]
    · intro us hus
      rw [eq]
      simp only [renameConstantVal, ConLeche.ConstantInfo.toConstantVal, List.map_id,
        renameExpr_instantiateLevelParams]

theorem pushed_recsT (p : ConLeche.BlockShape) :
    ∀ (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr)) (m : Nat)
      (env : ConLeche.Env), Pushed (ConLeche.consBlockRecsT p m L env) env (L.map (·.1))
  | [], m, env => ⟨[], rfl, by simp, by simp⟩
  | (cv, M, rhss) :: L, m, env => by
    obtain ⟨L', e, mm, f⟩ := pushed_recsT p L (m + 1)
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) (ConLeche.recKExpected p M)
        (ConLeche.generatedRules (p.rulePrefixAt m) M rhss) :: env.consts, env.tables⟩
    refine ⟨L' ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) (ConLeche.recKExpected p M)
      (ConLeche.generatedRules (p.rulePrefixAt m) M rhss)], ?_, ?_, ?_⟩
    · show (ConLeche.consBlockRecsT p (m + 1) L _).consts = _
      rw [e]; simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (mm x hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self ..
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · obtain ⟨x, hx, e⟩ := f c hc
        exact ⟨x, List.mem_append_left _ hx, e⟩

/-- **The generated constants at the renamed shape and renamed computed types are the renamed
generated constants.** -/
theorem generatedConsts_rename (r : ConLeche.Name → ConLeche.Name) (sh : ConLeche.BlockShape)
    (gtys : List ConLeche.Expr) :
    PublicCheck.generatedConsts (renameBlockShape r sh).recs (gtys.map (renameExpr r id)) =
      (PublicCheck.generatedConsts sh.recs gtys).map (renameConstantVal r id) := by
  unfold PublicCheck.generatedConsts
  simp only [renameBlockShape, List.map_map, List.zip_map]
  rfl

section Generated
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = n.constant i)

include cert inj hr in
/-- **The constructor view's lookups survive a push of recursor-named constants.** -/
theorem relaxed_ctorView_lookups_pushed (T2 T3 : ConLeche.Env)
    (pushed2 : Pushed T2 s.env (FCV n p ++ CCV n p)) {cvs : List ConLeche.ConstantVal}
    (pushed3 : Pushed T3 T2 cvs)
    (hnames : ∀ cv ∈ cvs, ∃ c ∈ Rc p, cv.name = n.constant c.index) :
    InstRenamedLookups r (PublicCheck.ctorView src p) T3 := by
  have step2 := relaxed_ctorStage_step cert n inj s T2 pushed2
  refine instRenamedLookups_of_typeLookup step2.1 (fun c ar q t h => ?_) r hr
  obtain ⟨ci, hit, rest⟩ := step2.2 c ar q t h
  have apart : ∀ cv ∈ cvs, cv.name ≠ n.constant c := by
    intro cv hcv
    obtain ⟨c', hc', hn⟩ := hnames cv hcv
    rw [hn]
    rcases h with h | ⟨x, hx, rfl, -, -⟩
    · exact relaxed_apart_old cert n inj c ar q t h c' (Rc_mem hc')
    · have idx := cert.fresh.1
      rw [constants_split] at idx
      have idx' : (((Fc p ++ Cc p) ++ Rc p).map (·.index)).Nodup := idx
      have idx'' : ((Fc p ++ Cc p).map (·.index) ++ (Rc p).map (·.index)).Nodup := by
        rw [← List.map_append]; exact idx'
      have disj := (List.nodup_append.mp idx'').2.2
      intro e
      have := inj _ _ e
      exact disj _ (List.mem_map_of_mem (f := (·.index)) hx) _
        (List.mem_map_of_mem (f := (·.index)) hc') this.symm
  exact ⟨ci, by rw [pushed3.old apart]; exact hit, rest⟩

/-- The names of the generated constants at a shape whose recursor constants are `RCV n p`. -/
theorem generated_names (sort : ConLeche.Level) (gtys : List ConLeche.Expr) :
    ∀ cv ∈ PublicCheck.generatedConsts (shapeAt n p sort).recs gtys,
      ∃ c ∈ Rc p, cv.name = n.constant c.index := by
  intro cv hcv
  unfold PublicCheck.generatedConsts at hcv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv
  have hq1 : q.1.cvR ∈ RCV n p := by
    rw [← recCVs_eq n p sort]
    exact List.mem_map_of_mem (List.of_mem_zip hq).1
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hq1
  exact ⟨c, hc, by simp only [← e]; rfl⟩

include cert inj hr in
/-- **The generated view reads the types of any environment pushing the generated constants** over
the constructors' environment. -/
theorem generatedView_lookups_of_pushed (T2 T3 : ConLeche.Env)
    (pushed2 : Pushed T2 s.env (FCV n p ++ CCV n p))
    (hlen : (PublicCheck.shape p w.sort).recs.length = w.gtys.length)
    (pushed3 : Pushed T3 T2
      (PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id)))) :
    InstRenamedLookups r
      (PublicCheck.generatedView (PublicCheck.ctorView src p)
        (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys)) T3 := by
  have hshape : renameBlockShape r (PublicCheck.shape p w.sort) = shapeAt n p w.sort :=
    VLean.FamilySoundness.NestedPublicShape.shapeAt_rename p n w.sort r hr
  have hgen : PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id)) =
      (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys).map
        (renameConstantVal r id) := by
    rw [← hshape]; exact generatedConsts_rename r _ _
  rw [hgen] at pushed3
  have old := relaxed_ctorView_lookups_pushed cert n inj s r hr T2 T3 pushed2 pushed3 (by
    rw [← hgen]; exact generated_names n w.sort _)
  refine generatedView_lookups old pushed3 ?_
  rw [← hgen]
  have hs : (shapeAt n p w.sort).recs.length = w.gtys.length := by
    rw [← hshape]; simpa [renameBlockShape] using hlen
  have e : (PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id))).map
      (·.name) = ((shapeAt n p w.sort).recs.map (·.cvR)).map (·.name) := by
    unfold PublicCheck.generatedConsts
    rw [List.map_map]
    rw [show ((fun x : ConLeche.ConstantVal => x.name) ∘ fun q : ConLeche.RecShape × ConLeche.Expr =>
        ({ q.1.cvR with type := q.2 } : ConLeche.ConstantVal)) =
        ((fun x : ConLeche.RecShape => x.cvR.name) ∘ Prod.fst) from rfl, ← List.map_map,
      List.map_fst_zip (by simpa using Nat.le_of_eq hs), List.map_map]
    rfl
  rw [e, recCVs_eq]
  have all := relaxed_names_nodup cert n inj
  simp only [List.map_append] at all
  exact (List.nodup_append.mp all).2.1

include cert inj hr in
/-- **The rule-less recursor environment `classFeR`** over the constructors' environment, built with
the generated constants. -/
theorem generatedView_lookups_bare (sort : ConLeche.Level) (Ms : List ConLeche.TargetMajor)
    (recCls : List Nat) (hrc : recCls.length = (shapeAt n p w.sort).recs.length)
    (hlen : (PublicCheck.shape p w.sort).recs.length = w.gtys.length) :
    InstRenamedLookups r
      (PublicCheck.generatedView (PublicCheck.ctorView src p)
        (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys))
      (ConLeche.classFeR ((shapeAt n p w.sort).withSort sort) Ms
        (PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id))) recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt n p w.sort) sort))).env := by
  have hshape : renameBlockShape r (PublicCheck.shape p w.sort) = shapeAt n p w.sort :=
    VLean.FamilySoundness.NestedPublicShape.shapeAt_rename p n w.sort r hr
  have hs : (shapeAt n p w.sort).recs.length = w.gtys.length := by
    rw [← hshape]; simpa [renameBlockShape] using hlen
  have h3 := pushed_recs ((shapeAt n p w.sort).withSort sort)
    (((PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id))).zip recCls).map
      fun (cv, c) => (cv, (Ms.getD c default).nIdx)) 0
    (ConLeche.mkFEnv (ctorEnv s.env (shapeAt n p w.sort) sort))
  have e : (((PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id))).zip
      recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)).map (·.1) =
      PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id)) := by
    rw [List.map_map]
    have : ((PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id))).zip
        recCls).map Prod.fst =
        PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id)) := by
      apply List.map_fst_zip
      simp [PublicCheck.generatedConsts, hrc, hs]
    simpa [Function.comp_def] using this
  rw [e] at h3
  exact generatedView_lookups_of_pushed cert n inj s r hr _ _ (ctor_pushed n s (w := w.toWitness) sort)
    hlen h3

include cert inj hr in
/-- **The environment `consBlockRecsT` with the generated rules**: the same constants. -/
theorem generatedView_lookups_rules (sort : ConLeche.Level)
    (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (hL : L.map (·.1) =
      PublicCheck.generatedConsts (shapeAt n p w.sort).recs (w.gtys.map (renameExpr r id)))
    (hlen : (PublicCheck.shape p w.sort).recs.length = w.gtys.length) :
    InstRenamedLookups r
      (PublicCheck.generatedView (PublicCheck.ctorView src p)
        (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys))
      (ConLeche.consBlockRecsT ((shapeAt n p w.sort).withSort sort) 0 L
        (ctorEnv s.env (shapeAt n p w.sort) sort)) := by
  have h3 := pushed_recsT ((shapeAt n p w.sort).withSort sort) L 0
    (ctorEnv s.env (shapeAt n p w.sort) sort)
  rw [hL] at h3
  exact generatedView_lookups_of_pushed cert n inj s r hr _ _ (ctor_pushed n s (w := w.toWitness) sort)
    hlen h3

include hr in
/-- **The preceding view reads the types of the history's environment.** -/
theorem relaxed_beforeView_lookups : InstRenamedLookups r src.environment s.env :=
  instRenamedLookups_of_typeLookup (VLean.FamilySoundness.NestedSourcesBridge.sources_sourceView src)
    (fun c ar q t h => s.agreements.environment.typeLookup c ar q t h) r hr

end Generated

end VLean.FamilySoundness.NestedRelaxedStagedTypes
