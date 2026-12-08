import Proof.Families.NestedStageRigid
import Proof.Families.NestedStagedTypes

/-!
# Rigid leaves at the later stages

`NestedStageRigid.stageFormers_history` discharges the family callback at the former stage. Here the
callback is stated for any stage whose `isInd` column implies the former stage's, and then for the
constructor stage, the rule stage (`p.staged`, with the auxiliary recursors) and the stages of the
generated and stream environments:

* `stageFormers_of_cover`: any stage context `S` all of whose `isInd` slots are old slots or former
  slots of the block gets `StageFormers S env` at the history naming, for any environment `env`
  that keeps the prefix model's lookups and stores the block's former names as inductive formers.
* `isInd_ctorStage`, `isInd_ruleStage`: the cover for the constructor and rule stages. Constructor,
  recursor and auxiliary entries are never inductive slots.
* `pushed_keeps`, `pushed_formers`: pushing constants whose names avoid the kept and former names
  (constructors, rule-less or rule-carrying recursors) preserves those lookups; `pushed_recsT`
  covers `consBlockRecsT`, so the generated environment with its rules is a push of the
  constructors' one. A recursor record is never an inductive record, so no new `indInfo` appears.
* `stageFormers_later`: the callbacks at each later stage, from the lookups of the former stage's
  environment and the name apartness of the pushed constants.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedLaterStageRigid
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedInertBridge VLean.FamilySoundness.NestedFormerNames
  VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedSourcesBridge
  VLean.FamilySoundness.NestedSourceAvoid VLean.FamilySoundness.NestedStagedInert
  VLean.FamilySoundness.NestedStageRigid VLean.FamilySoundness.NestedStagedTypes
  VLean.Families.NestedLiteralWhnf

/-! ## The `isInd` column at each stage -/

theorem isInd_withTypes {roles : Roles} {Γ : Context} {b : Block} {es : List Entry} {i : Nat}
    (h : (withTypes Γ b roles es).2.isInd i = true) :
    Γ.2.isInd i = true ∨ ∃ m ∈ b.members, m.former.index = i := by
  unfold withTypes at h
  simp only at h
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [hf] at h; exact .inl (by simpa using h)
  | some e =>
    rw [hf] at h
    have mem := List.mem_of_find?_eq_some hf
    have idx : e.constant.index = i := by simpa using List.find?_some hf
    rcases entry_cases mem with ⟨j, m, hm, rfl⟩ | ⟨j, k, m, d, hm, hd, rfl⟩ | ⟨j, m, hm, rfl⟩
    · exact .inr ⟨m, List.mem_of_getElem? hm, idx⟩
    · simp at h
    · simp at h

theorem isInd_auxTypes {p : PublicBlock} {Γ : Context} {typed : Bool} {i : Nat}
    (h : (p.auxTypes Γ typed).2.isInd i = true) : Γ.2.isInd i = true := by
  unfold PublicBlock.auxTypes at h
  simp only at h
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none => rw [hf] at h; simpa using h
  | some a => rw [hf] at h; simp at h

/-- **The constructor stage's inductive slots are old or former slots.** -/
theorem isInd_ctorStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.ctorStage before p roles).2.isInd i = true) :
    before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i :=
  isInd_withTypes h

/-- **The rule stage's inductive slots (the staged block with its auxiliary recursors) are old or
former slots.** -/
theorem isInd_ruleStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.ruleStage before p roles).2.isInd i = true) :
    before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i :=
  isInd_withTypes (isInd_auxTypes h)

/-! ## The generic callback -/

/-- **`StageFormers` at the history naming for any stage covered by old and former slots.** -/
theorem stageFormers_of_cover {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env)
    {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (ready : s.NestedReady) {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (ps : List ConLeche.Name) {S : Context}
    (cover : ∀ i, S.2.isInd i = true →
      before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i) :
    StageFormers S env (declarationNames (historyNames xs (base.consts.map (·.name))) ps) := by
  intro i arity template provider typed ind
  rcases cover i ind with old | ⟨m, hm, rfl⟩
  · obtain ⟨cv, caps, hit⟩ := isInd_stored s ready previous old
    obtain ⟨b, o, m, hm, rfl⟩ := isInd_origin previous old
    exact ⟨⟨cv, caps, keep _ _ hit⟩, formerName_not_natOp full suffix previous base old,
      formerHead_ne_natZero (formerHead_cases full (origin_suffix suffix o) hm base)⟩
  · exact ⟨new m hm, former_name_not_natOp full seen base hm,
      formerHead_ne_natZero (formerHead_cases full (.inr ⟨p, seen, rfl⟩) hm base)⟩

/-- **`StageAxioms` at the history naming** at any environment keeping the model's lookups, for any
stage whose axiom and opaque slots are old. -/
theorem stageAxioms_of_keep {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (base : ConLeche.Env) {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    {env : ConLeche.Env} (keep : Keeps s.env env) (ps : List ConLeche.Name) {S : Context}
    (cover : ∀ i, (S.1.kind i = .axiomSlot ∨ S.1.kind i = .opaqueSlot) →
      before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot) :
    StageAxioms S env (declarationNames (historyNames xs (base.consts.map (·.name))) ps) := by
  intro i k
  have old := cover i k
  obtain ⟨cv, hit⟩ := axiom_stored s previous old
  exact ⟨⟨cv, keep _ _ hit⟩, axiomName_not_natOp full suffix previous base old⟩

theorem kind_ctorStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.ctorStage before p roles).1.kind i = .axiomSlot ∨
      (PublicCheck.ctorStage before p roles).1.kind i = .opaqueSlot) :
    before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot :=
  kind_withTypes h

theorem kind_formerStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.formerStage before p roles).1.kind i = .axiomSlot ∨
      (PublicCheck.formerStage before p roles).1.kind i = .opaqueSlot) :
    before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot :=
  kind_withTypes h

theorem kind_ruleStage {before : Context} {p : PublicBlock} {roles : Roles} {i : Nat}
    (h : (PublicCheck.ruleStage before p roles).1.kind i = .axiomSlot ∨
      (PublicCheck.ruleStage before p roles).1.kind i = .opaqueSlot) :
    before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot :=
  kind_withTypes (kind_auxTypes h)

/-! ## Lookups through the pushes -/

/-- Pushing constants whose names avoid every kept name keeps the kept lookups. -/
theorem pushed_keeps {E below T : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    (h : Pushed T below cvs) (keep : Keeps E below)
    (apart : ∀ k ci, E.find? k = some ci → ∀ cv ∈ cvs, cv.name ≠ k) : Keeps E T := by
  intro k ci hit
  rw [h.old (apart k ci hit)]
  exact keep k ci hit

/-- Pushing constants whose names avoid the block's former names keeps the former lookups. -/
theorem pushed_formers {below T : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    (h : Pushed T below cvs) {names : List ConLeche.Name}
    (new : ∀ k ∈ names, ∃ cv caps, below.find? k = some (.indInfo cv caps))
    (apart : ∀ k ∈ names, ∀ cv ∈ cvs, cv.name ≠ k) :
    ∀ k ∈ names, ∃ cv caps, T.find? k = some (.indInfo cv caps) := by
  intro k hk
  obtain ⟨cv, caps, hit⟩ := new k hk
  exact ⟨cv, caps, by rw [h.old (apart k hk)]; exact hit⟩

theorem pushed_recsT (p : ConLeche.BlockShape) :
    ∀ (m : Nat) (L : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
      (env : ConLeche.Env), Pushed (ConLeche.consBlockRecsT p m L env) env (L.map (·.1))
  | _, [], env => ⟨[], rfl, by simp, by simp⟩
  | m, (cv, M, rhss) :: L, env => by
    obtain ⟨L', e, mm, f⟩ := pushed_recsT p (m + 1) L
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

/-! ## The callbacks at the later stages -/

section Later
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List Declaration} {Γ₀ before : Context} {p : PublicBlock}
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : Declaration.nested p ∈ xs) (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
  (ready : s.NestedReady) (roles : Roles) (ps : List ConLeche.Name)

/-- The former names of the block, at the history naming. -/
def formerNames (xs : List Declaration) (base : ConLeche.Env) (p : PublicBlock) : List ConLeche.Name :=
  p.original.members.map fun m => (historyNames xs (base.consts.map (·.name))).constant m.former.index

include full suffix previous seen s ready in
/-- **The callback at the constructor stage**, at any environment keeping the model's lookups and
storing the former names. -/
theorem stageFormers_ctorStage {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps)) :
    StageFormers (PublicCheck.ctorStage before p roles) env
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_of_cover full suffix previous seen base s ready keep new ps
    (fun _ h => isInd_ctorStage h)

include full suffix previous seen s ready in
/-- **The callback at the rule stage** (the staged block with its auxiliary recursors). -/
theorem stageFormers_ruleStage {env : ConLeche.Env} (keep : Keeps s.env env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps)) :
    StageFormers (PublicCheck.ruleStage before p roles) env
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_of_cover full suffix previous seen base s ready keep new ps
    (fun _ h => isInd_ruleStage h)

include full suffix previous seen s ready in
/-- **The callback at the stage of a pushed environment.** `env` is the former environment's push of
constants `cvs` (constructors, rule-less generated recursors, or the recursors with their generated
rules); the lookups of the former environment survive when the pushed names avoid the model's kept
names and the block's former names. Any later stage whose `isInd` slots are covered is served. -/
theorem stageFormers_pushed {env₀ env : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    (keep : Keeps s.env env₀)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env₀.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (pushed : Pushed env env₀ cvs)
    (apartKept : ∀ k ci, s.env.find? k = some ci → ∀ cv ∈ cvs, cv.name ≠ k)
    (apartNew : ∀ m ∈ p.original.members, ∀ cv ∈ cvs,
      cv.name ≠ (historyNames xs (base.consts.map (·.name))).constant m.former.index)
    {S : Context}
    (cover : ∀ i, S.2.isInd i = true →
      before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i) :
    StageFormers S env (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_of_cover full suffix previous seen base s ready (pushed_keeps pushed keep apartKept)
    (fun m hm => by
      obtain ⟨cv, caps, hit⟩ := new m hm
      exact ⟨cv, caps, by rw [pushed.old (apartNew m hm)]; exact hit⟩) ps cover

include full suffix previous seen s ready in
/-- **The callback at the constructor environment** (`consBlockCtors` on the former environment). -/
theorem stageFormers_ctorEnv {env₀ : ConLeche.Env} (nP : Nat)
    (groups : List (ConLeche.Name × List (ConLeche.ConstantVal × Nat)))
    (keep : Keeps s.env env₀)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env₀.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (apartKept : ∀ k ci, s.env.find? k = some ci →
      ∀ cv ∈ groups.flatMap (fun g => g.2.map (·.1)), cv.name ≠ k)
    (apartNew : ∀ m ∈ p.original.members, ∀ cv ∈ groups.flatMap (fun g => g.2.map (·.1)),
      cv.name ≠ (historyNames xs (base.consts.map (·.name))).constant m.former.index)
    {S : Context}
    (cover : ∀ i, S.2.isInd i = true →
      before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i) :
    StageFormers S (ConLeche.consBlockCtors nP groups env₀)
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_pushed full suffix previous seen base s ready ps keep new (pushed_ctors nP groups env₀)
    apartKept apartNew cover

include full suffix previous seen s ready in
/-- **The callback at the generated environment with its rules** (`consBlockRecsT` on the
constructor environment): the recursor records, rules included, add no inductive record. -/
theorem stageFormers_generatedEnv {env₀ : ConLeche.Env} (bp : ConLeche.BlockShape) (m₀ : Nat)
    (out : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (keep : Keeps s.env env₀)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      env₀.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (apartKept : ∀ k ci, s.env.find? k = some ci → ∀ g ∈ out, g.1.name ≠ k)
    (apartNew : ∀ m ∈ p.original.members, ∀ g ∈ out,
      g.1.name ≠ (historyNames xs (base.consts.map (·.name))).constant m.former.index)
    {S : Context}
    (cover : ∀ i, S.2.isInd i = true →
      before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i) :
    StageFormers S (ConLeche.consBlockRecsT bp m₀ out env₀)
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_pushed full suffix previous seen base s ready ps keep new (pushed_recsT bp m₀ out env₀)
    (fun k ci hk cv hcv => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv
      exact apartKept k ci hk g hg)
    (fun m hm cv hcv => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv
      exact apartNew m hm g hg) cover

include full suffix previous seen s ready in
/-- **The callback at the rule-less generated environment** (`classFeR`'s `consBlockRecsBareF`). -/
theorem stageFormers_bareEnv {fe : ConLeche.FEnv} (bp : ConLeche.BlockShape) (m₀ : Nat)
    (L : List (ConLeche.ConstantVal × Nat))
    (keep : Keeps s.env fe.env)
    (new : ∀ m ∈ p.original.members, ∃ cv caps,
      fe.env.find? ((historyNames xs (base.consts.map (·.name))).constant m.former.index) =
        some (.indInfo cv caps))
    (apartKept : ∀ k ci, s.env.find? k = some ci → ∀ x ∈ L, x.1.name ≠ k)
    (apartNew : ∀ m ∈ p.original.members, ∀ x ∈ L,
      x.1.name ≠ (historyNames xs (base.consts.map (·.name))).constant m.former.index)
    {S : Context}
    (cover : ∀ i, S.2.isInd i = true →
      before.2.isInd i = true ∨ ∃ m ∈ p.original.members, m.former.index = i) :
    StageFormers S (ConLeche.consBlockRecsBareF bp m₀ L fe).env
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageFormers_pushed full suffix previous seen base s ready ps keep new (pushed_recs bp L m₀ fe)
    (fun k ci hk cv hcv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcv
      exact apartKept k ci hk x hx)
    (fun m hm cv hcv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcv
      exact apartNew m hm x hx) cover

end Later

/-- **`StageAxioms` at the rule-less generated environment.** -/
theorem stageAxioms_bareEnv {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (base : ConLeche.Env) {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    {fe : ConLeche.FEnv} (bp : ConLeche.BlockShape) (m₀ : Nat)
    (L : List (ConLeche.ConstantVal × Nat)) (keep : Keeps s.env fe.env)
    (apartKept : ∀ k ci, s.env.find? k = some ci → ∀ x ∈ L, x.1.name ≠ k)
    (ps : List ConLeche.Name) {S : Context}
    (cover : ∀ i, (S.1.kind i = .axiomSlot ∨ S.1.kind i = .opaqueSlot) →
      before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot) :
    StageAxioms S (ConLeche.consBlockRecsBareF bp m₀ L fe).env
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageAxioms_of_keep full suffix previous base s
    (pushed_keeps (pushed_recs bp L m₀ fe) keep (fun k ci hk cv hcv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcv
      exact apartKept k ci hk x hx)) ps cover

/-- **`StageAxioms` at the generated environment with its rules.** -/
theorem stageAxioms_generatedEnv {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List Declaration} {Γ₀ before : Context}
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (base : ConLeche.Env) {a : Nat → List Nat → V}
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    {env₀ : ConLeche.Env} (bp : ConLeche.BlockShape) (m₀ : Nat)
    (out : List (ConLeche.ConstantVal × ConLeche.TargetMajor × List ConLeche.Expr))
    (keep : Keeps s.env env₀) (apartKept : ∀ k ci, s.env.find? k = some ci → ∀ g ∈ out, g.1.name ≠ k)
    (ps : List ConLeche.Name) {S : Context}
    (cover : ∀ i, (S.1.kind i = .axiomSlot ∨ S.1.kind i = .opaqueSlot) →
      before.1.kind i = .axiomSlot ∨ before.1.kind i = .opaqueSlot) :
    StageAxioms S (ConLeche.consBlockRecsT bp m₀ out env₀)
      (declarationNames (historyNames xs (base.consts.map (·.name))) ps) :=
  stageAxioms_of_keep full suffix previous base s
    (pushed_keeps (pushed_recsT bp m₀ out env₀) keep (fun k ci hk cv hcv => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcv
      exact apartKept k ci hk g hg)) ps cover



end VLean.FamilySoundness.NestedLaterStageRigid
