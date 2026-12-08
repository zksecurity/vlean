import Proof.Families.NestedPublicShape
import Proof.Families.NestedStageViews
import Proof.Families.NestedLiteralBlock
import Proof.TermAdmission.HistoryModel
import Proof.CoreSoundness.RuleObservations

/-!
# The stage views read the types of the actual stage environments

The finite views `formerView`, `ctorView` and `ruleView` of the public certificate, extended by the
block's typed entries, are renamed lookups into the environments the checker holds at those stages:
the formers consed on the prefix environment, the constructors consed on those, and the rule-less
generated recursors consed on those. The old part of every view is the prefix's own typing; the
new entries are the block's constants at their internal names. The proof reads only the constants
the stages push, not their kinds or capabilities.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedStagedTypes
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Families.Nested.PublicCheck (indexNames formals extendView typedEntry recursorFormals
  Syntax formerView ctorView ruleView)
open VLean.FamilySoundness.NestedSourceView
open VLean.Core.Admission VLean.TermAdmission
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups)

/-! ## What a stage pushes -/

/-- `T` is `below` with constants pushed in front whose values are exactly `cvs`. -/
def Pushed (T below : ConLeche.Env) (cvs : List ConLeche.ConstantVal) : Prop :=
  ∃ L : List ConLeche.ConstantInfo, T.consts = L ++ below.consts ∧
    (∀ x ∈ L, x.toConstantVal ∈ cvs) ∧ (∀ cv ∈ cvs, ∃ x ∈ L, x.toConstantVal = cv)

theorem Pushed.refl (E : ConLeche.Env) : Pushed E E [] := ⟨[], rfl, by simp, by simp⟩

theorem Pushed.trans {T2 T1 T0 : ConLeche.Env} {c2 c1 : List ConLeche.ConstantVal}
    (h2 : Pushed T2 T1 c2) (h1 : Pushed T1 T0 c1) : Pushed T2 T0 (c2 ++ c1) := by
  obtain ⟨L2, e2, m2, f2⟩ := h2
  obtain ⟨L1, e1, m1, f1⟩ := h1
  refine ⟨L2 ++ L1, by rw [e2, e1, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (m2 x hx)
    · exact List.mem_append_right _ (m1 x hx)
  · intro cv hcv
    rcases List.mem_append.mp hcv with hcv | hcv
    · obtain ⟨x, hx, e⟩ := f2 cv hcv
      exact ⟨x, List.mem_append_left _ hx, e⟩
    · obtain ⟨x, hx, e⟩ := f1 cv hcv
      exact ⟨x, List.mem_append_right _ hx, e⟩

theorem Pushed.congr {T below : ConLeche.Env} {c c' : List ConLeche.ConstantVal}
    (h : Pushed T below c) (same : ∀ cv, cv ∈ c ↔ cv ∈ c') : Pushed T below c' := by
  obtain ⟨L, e, m, f⟩ := h
  exact ⟨L, e, fun x hx => (same _).mp (m x hx), fun cv hcv => f cv ((same _).mpr hcv)⟩

theorem pushed_inds (p₁ : ConLeche.BlockShape) (isRec : Bool) :
    ∀ (cvs : List ConLeche.ConstantVal) (i : Nat) (env : ConLeche.Env),
      Pushed (ConLeche.consBlockInds p₁ isRec cvs i env) env cvs
  | [], i, env => ⟨[], rfl, by simp, by simp⟩
  | cv :: cvs, i, env => by
    obtain ⟨L, e, m, f⟩ := pushed_inds p₁ isRec cvs (i + 1)
      ⟨.indInfo cv (ConLeche.blockCapsAt p₁ i isRec) :: env.consts, env.tables⟩
    refine ⟨L ++ [.indInfo cv (ConLeche.blockCapsAt p₁ i isRec)], ?_, ?_, ?_⟩
    · show (ConLeche.consBlockInds p₁ isRec cvs (i + 1) _).consts = _
      rw [e]; simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (m x hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self ..
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · obtain ⟨x, hx, e⟩ := f c hc
        exact ⟨x, List.mem_append_left _ hx, e⟩

theorem pushed_sumCtors (nP : Nat) (T : ConLeche.Name) :
    ∀ (cs : List (ConLeche.ConstantVal × Nat)) (env : ConLeche.Env),
      Pushed (ConLeche.consSumCtors nP T cs env) env (cs.map (·.1))
  | [], env => ⟨[], rfl, by simp, by simp⟩
  | c :: cs, env => by
    obtain ⟨L, e, m, f⟩ := pushed_sumCtors nP T cs
      ⟨.ctorInfo c.1 nP c.2 T :: env.consts, env.tables⟩
    refine ⟨L ++ [.ctorInfo c.1 nP c.2 T], ?_, ?_, ?_⟩
    · show (ConLeche.consSumCtors nP T cs _).consts = _
      rw [e]; simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (m x hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self ..
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hcv
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · obtain ⟨x, hx, e⟩ := f cv hcv
        exact ⟨x, List.mem_append_left _ hx, e⟩

theorem pushed_ctors (nP : Nat) :
    ∀ (groups : List (ConLeche.Name × List (ConLeche.ConstantVal × Nat))) (env : ConLeche.Env),
      Pushed (ConLeche.consBlockCtors nP groups env) env (groups.flatMap fun g => g.2.map (·.1))
  | [], env => ⟨[], rfl, by simp, by simp⟩
  | (T, cs) :: groups, env => by
    have h1 := pushed_sumCtors nP T cs env
    have h2 := pushed_ctors nP groups (ConLeche.consSumCtors nP T cs env)
    have := (h2.trans h1).congr (c' := ((T, cs) :: groups).flatMap fun g => g.2.map (·.1)) (by
      intro cv; simp only [List.mem_append, List.flatMap_cons]; exact Or.comm)
    simpa only [ConLeche.consBlockCtors] using this

theorem pushed_recs (p : ConLeche.BlockShape) :
    ∀ (L : List (ConLeche.ConstantVal × Nat)) (m : Nat) (fe : ConLeche.FEnv),
      Pushed (ConLeche.consBlockRecsBareF p m L fe).env fe.env (L.map (·.1))
  | [], m, fe => ⟨[], rfl, by simp, by simp⟩
  | (cv, nI) :: L, m, fe => by
    obtain ⟨L', e, mm, f⟩ := pushed_recs p L (m + 1)
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
    refine ⟨L' ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_, ?_⟩
    · show (ConLeche.consBlockRecsBareF p (m + 1) L _).env.consts = _
      rw [e]; simp [ConLeche.FEnv.push]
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

/-! ## Lookups through the pushes -/

theorem unique_of_nodup_map {α β : Type} (f : α → β) :
    ∀ (L : List α), (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y
  | [], _, x, hx, _, _, _ => nomatch hx
  | a :: L, nd, x, hx, y, hy, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with hxa | hxL <;> rcases List.mem_cons.mp hy with hya | hyL
    · exact hxa.trans hya.symm
    · subst hxa
      exact absurd (by rw [h]; exact List.mem_map_of_mem (f := f) hyL) nd.1
    · subst hya
      exact absurd (by rw [← h]; exact List.mem_map_of_mem (f := f) hxL) nd.1
    · exact unique_of_nodup_map f L nd.2 x hxL y hyL h

theorem Pushed.old {T below : ConLeche.Env} {cvs : List ConLeche.ConstantVal} (h : Pushed T below cvs)
    {key : ConLeche.Name} (hk : ∀ cv ∈ cvs, cv.name ≠ key) : T.find? key = below.find? key := by
  obtain ⟨L, e, m, -⟩ := h
  unfold ConLeche.Env.find?
  rw [e, List.find?_append]
  have : L.find? (fun x => x.name == key) = none := by
    rw [List.find?_eq_none]
    intro x hx hb
    exact hk _ (m x hx) (by simpa [ConLeche.ConstantInfo.name] using hb)
  rw [this]; rfl

theorem Pushed.new {T below : ConLeche.Env} {cvs : List ConLeche.ConstantVal} (h : Pushed T below cvs)
    (nd : (cvs.map (·.name)).Nodup) {cv : ConLeche.ConstantVal} (hcv : cv ∈ cvs) :
    ∃ ci, T.find? cv.name = some ci ∧ ci.toConstantVal = cv := by
  obtain ⟨L, e, m, f⟩ := h
  obtain ⟨x, hx, ex⟩ := f cv hcv
  have hsome : (L.find? (fun y => y.name == cv.name)).isSome = true :=
    List.find?_isSome.mpr ⟨x, hx, by simp [ConLeche.ConstantInfo.name, ex]⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have ymem := List.mem_of_find?_eq_some hy
  have yname : y.name = cv.name := by simpa using List.find?_some hy
  have same : y.toConstantVal = cv :=
    unique_of_nodup_map (·.name) cvs nd _ (m y ymem) _ hcv (by simpa [ConLeche.ConstantInfo.name] using yname)
  refine ⟨y, ?_, same⟩
  unfold ConLeche.Env.find?
  rw [e, List.find?_append, hy]; rfl

/-- The environment `T` types every raw slot `E` types, at its internal name. -/
def TypeLookup (n : Names) (E : Environment) (T : ConLeche.Env) : Prop :=
  ∀ c arity q t, E.constType c arity t q → ∃ ci, T.find? (n.constant c) = some ci ∧
    ci.toConstantVal.levelParams.length = arity ∧ ci.toConstantVal.levelParams.Nodup ∧
    ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t

/-- The environment `E` extended by the typed constants `cs` at the universe names `ps`. -/
def stageEnv (E : Environment) (ps : List ConLeche.Name) (cs : List Constant) : Environment :=
  { E with constType := fun c a t q => E.constType c a t q ∨
      ∃ x ∈ cs, x.index = c ∧ a = ps.length ∧ t = x.type }

theorem TypeLookup.extend {n : Names} {E : Environment} {T0 T : ConLeche.Env}
    (old : TypeLookup n E T0) {cvs : List ConLeche.ConstantVal} (pushed : Pushed T T0 cvs)
    (nd : (cvs.map (·.name)).Nodup) (ps : List ConLeche.Name) (hps : ps.Nodup) (cs : List Constant)
    (typed : ∀ c ∈ cs, ∃ cv ∈ cvs, cv.name = n.constant c.index ∧ cv.levelParams = ps ∧
      cv.type = term (declarationNames n ps) id c.type)
    (apart : ∀ c arity q t, E.constType c arity t q → ∀ cv ∈ cvs, cv.name ≠ n.constant c) :
    TypeLookup n (stageEnv E ps cs) T := by
  intro c arity q t h
  rcases h with h | ⟨x, hx, rfl, rfl, rfl⟩
  · obtain ⟨ci, hit, rest⟩ := old c arity q t h
    refine ⟨ci, ?_, rest⟩
    rw [pushed.old (apart c arity q t h)]
    exact hit
  · obtain ⟨cv, hcv, hn, hl, ht⟩ := typed x hx
    obtain ⟨ci, hit, eq⟩ := pushed.new nd hcv
    rw [← hn]
    refine ⟨ci, hit, ?_, ?_, ?_⟩
    · rw [eq, hl]
    · rw [eq, hl]; exact hps
    · rw [eq, ht, hl]

/-! ## The block's constants -/

theorem mapFst' {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    (xs.zipIdx i).map (fun x => f x.1) = xs.map f := by
  change (xs.zipIdx i).map (f ∘ Prod.fst) = xs.map f
  rw [← List.map_map, List.zipIdx_map_fst]

theorem flatMapFst' {α β : Type} (f : α → List β) (xs : List α) (i : Nat) :
    (xs.zipIdx i).flatMap (fun x => f x.1) = xs.flatMap f := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => simp only [List.zipIdx_cons, List.flatMap_cons, ih]

theorem formers_const (b : Block) : b.formers.map (·.constant) = b.members.map (·.former) := by
  simp only [Block.formers, List.map_map, Function.comp_def]
  exact mapFst' (fun m : Member => m.former) b.members 0

theorem ctors_const (b : Block) :
    b.constructors.map (·.constant) = b.members.flatMap fun m => m.ctors.map (·.toConstant) := by
  simp only [Block.constructors, List.map_flatMap, List.map_map, Function.comp_def]
  have := flatMapFst' (fun m : Member => m.ctors.map (·.toConstant)) b.members 0
  rw [← this]
  congr 1
  funext x
  exact mapFst' (fun c : Constructor => c.toConstant) x.1.ctors 0

theorem recs_const (b : Block) : b.recursors.map (·.constant) = b.members.map (·.recursor) := by
  simp only [Block.recursors, List.map_map, Function.comp_def]
  exact mapFst' (fun m : Member => m.recursor) b.members 0

theorem pubRecs_const (p : PublicBlock) :
    p.recursors.map (·.constant) = p.original.members.map (·.recursor) ++ p.auxiliary.map (·.constant) := by
  simp [PublicBlock.recursors, List.map_map, Function.comp_def]

theorem indices_split (p : PublicBlock) :
    p.constants.map (·.index) =
      (p.original.formers.map (·.constant) ++ p.original.constructors.map (·.constant) ++
        p.recursors.map (·.constant)).map (·.index) := by
  rw [pubRecs_const, ← recs_const]
  simp [PublicBlock.constants, Block.entries, List.map_append, List.append_assoc, Function.comp_def]

/-! ## One stage -/

/-- **A view extended by typed constants is a source view of the extended typing and its types are
read in the environment that pushed them.** -/
theorem stage_step {n : Names} {E0 : Environment} {view0 : ConLeche.Env} {T0 T : ConLeche.Env}
    (hview : SourceView E0 indexNames view0) (old : TypeLookup n E0 T0)
    {cvs : List ConLeche.ConstantVal} (pushed : Pushed T T0 cvs) (nd : (cvs.map (·.name)).Nodup)
    (ps : List ConLeche.Name) (hps : ps.Nodup) (cs : List Constant)
    (typed : ∀ c ∈ cs, ∃ cv ∈ cvs, cv.name = n.constant c.index ∧ cv.levelParams = ps ∧
      cv.type = term (declarationNames n ps) id c.type)
    (apart : ∀ c arity q t, E0.constType c arity t q → ∀ cv ∈ cvs, cv.name ≠ n.constant c)
    (bounds : ∀ c ∈ cs, Syntax ps.length c.type) :
    SourceView (stageEnv E0 ps cs) indexNames (extendView view0 ps cs) ∧
      TypeLookup n (stageEnv E0 ps cs) T := by
  refine ⟨?_, TypeLookup.extend old pushed nd ps hps cs typed apart⟩
  exact VLean.Core.Families.Nested.PublicCheck.extendView_sourceView
    (VLean.Core.Families.Nested.PublicCheck.sourceView_mono hview (fun _ _ _ _ h => Or.inl h))
    ps hps cs (fun c hc => ⟨0, Or.inr ⟨c, hc, rfl, rfl, rfl⟩⟩) bounds

/-! ## The block's stages -/

theorem recursorFormals_length (b : Block) :
    (recursorFormals b).length = b.numUniverses + b.large.toNat := by
  unfold recursorFormals
  cases b.large <;> simp [VLean.FamilySoundness.NestedSourcesBridge.formals_length]

theorem recursorFormals_nodup (b : Block) : (recursorFormals b).Nodup := by
  unfold recursorFormals
  cases hl : b.large
  · exact VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _
  · simp only [↓reduceIte]
    refine List.nodup_cons.mpr ⟨?_, VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _⟩
    simp only [formals, List.mem_map, List.mem_range, PublicCheck.motiveName]
    rintro ⟨i, _, e⟩
    cases e

theorem constants_split (p : PublicBlock) :
    p.constants = p.original.formers.map (·.constant) ++ p.original.constructors.map (·.constant) ++
      p.recursors.map (·.constant) := by
  rw [pubRecs_const, ← recs_const]
  simp [PublicBlock.constants, Block.entries, List.map_append, List.append_assoc]

section Stages
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {src : PublicCheck.Sources before groups} {w : PublicCheck.Witness} {after : Context}
  (cert : PublicCheck.PublicCertificate roles groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)

/-- The block's three constant lists, as constants of the history. -/
def Fc (p : PublicBlock) : List Constant := p.original.formers.map (·.constant)
def Cc (p : PublicBlock) : List Constant := p.original.constructors.map (·.constant)
def Rc (p : PublicBlock) : List Constant := p.recursors.map (·.constant)

/-- Their values at the naming `n`. -/
def FCV (n : Names) (p : PublicBlock) : List ConLeche.ConstantVal :=
  (Fc p).map fun c => c.translate n (familyFormals p.original.numUniverses)
def CCV (n : Names) (p : PublicBlock) : List ConLeche.ConstantVal :=
  (Cc p).map fun c => c.translate n (familyFormals p.original.numUniverses)
def RCV (n : Names) (p : PublicBlock) : List ConLeche.ConstantVal :=
  (Rc p).map fun c => c.translate n p.original.recFormals

include cert inj in
theorem names_nodup : (((FCV n p ++ CCV n p) ++ RCV n p).map (·.name)).Nodup := by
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
theorem apart_old : ∀ c arity q t, before.1.constType c arity t q → ∀ x ∈ p.constants,
    n.constant x.index ≠ n.constant c := by
  intro c arity q t h x hx e
  obtain ⟨-, fresh⟩ := cert.fresh
  have := inj _ _ e
  obtain ⟨-, none⟩ := fresh x hx
  exact none arity t q (this ▸ h)

theorem Fc_mem {c : Constant} (h : c ∈ Fc p) : c ∈ p.constants := by
  rw [constants_split]; exact List.mem_append_left _ (List.mem_append_left _ h)

theorem Cc_mem {c : Constant} (h : c ∈ Cc p) : c ∈ p.constants := by
  rw [constants_split]; exact List.mem_append_left _ (List.mem_append_right _ h)

theorem Rc_mem {c : Constant} (h : c ∈ Rc p) : c ∈ p.constants := by
  rw [constants_split]; exact List.mem_append_right _ h

include cert inj in
theorem names_nodup_prefix :
    (((FCV n p ++ CCV n p)).map (·.name)).Nodup ∧ ((FCV n p).map (·.name)).Nodup := by
  have h := names_nodup cert n inj
  simp only [List.map_append] at h
  have h1 := (List.nodup_append.mp h).1
  refine ⟨by simpa only [List.map_append] using h1, (List.nodup_append.mp h1).1⟩

include cert inj in
theorem formerView_pushed_stage {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (T : ConLeche.Env)
    (pushed : Pushed T s.env (FCV n p)) :
    InstRenamedLookups r (PublicCheck.formerView src p) T := by
  have old : TypeLookup n before.1 s.env := fun c ar q t h => s.agreements.environment.typeLookup c ar q t h
  have step := stage_step (n := n) (E0 := before.1) (view0 := src.environment)
    (VLean.FamilySoundness.NestedSourcesBridge.sources_sourceView src) old pushed
    (names_nodup_prefix cert n inj).2 (formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _) (Fc p)
    (fun c hc => ⟨c.translate n (familyFormals p.original.numUniverses),
      List.mem_map.mpr ⟨c, hc, rfl⟩, rfl, rfl, rfl⟩)
    (by
      intro c ar q t h cv hcv
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact apart_old cert n inj c ar q t h c' (Fc_mem hc'))
    (by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact (cert.bounds.1 e (List.mem_append_left _ he)))
  exact instRenamedLookups_of_typeLookup step.1 step.2 r hr

include cert inj in
theorem ctorStage_step {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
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
    (names_nodup_prefix cert n inj).1 (formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _) (Fc p ++ Cc p)
    (fun c hc => ?_) ?_ ?_
  · refine ⟨c.translate n (familyFormals p.original.numUniverses), ?_, rfl, rfl, rfl⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro c ar q t h cv hcv
    rcases List.mem_append.mp hcv with hcv | hcv
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact apart_old cert n inj c ar q t h c' (Fc_mem hc')
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      exact apart_old cert n inj c ar q t h c' (Cc_mem hc')
  · intro c hc
    rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact cert.bounds.1 e (List.mem_append_left _ he)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact cert.bounds.1 e (List.mem_append_right _ he)

include cert inj in
theorem ctorView_pushed_stage {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (T : ConLeche.Env)
    (pushed : Pushed T s.env (FCV n p ++ CCV n p)) :
    InstRenamedLookups r (PublicCheck.ctorView src p) T :=
  let step := ctorStage_step cert n inj s T pushed
  instRenamedLookups_of_typeLookup step.1 step.2 r hr

include cert inj in
theorem ruleView_pushed_stage {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (T2 T3 : ConLeche.Env)
    (pushed2 : Pushed T2 s.env (FCV n p ++ CCV n p)) (pushed3 : Pushed T3 T2 (RCV n p)) :
    InstRenamedLookups r (PublicCheck.ruleView src p) T3 := by
  have step2 := ctorStage_step cert n inj s T2 pushed2
  have all := names_nodup cert n inj
  have nd3 : ((RCV n p).map (·.name)).Nodup := by
    simp only [List.map_append] at all
    exact (List.nodup_append.mp all).2.1
  have step3 := stage_step (n := n) step2.1 step2.2 pushed3 nd3 (recursorFormals p.original)
    (recursorFormals_nodup _) (Rc p)
    (fun c hc => ⟨c.translate n p.original.recFormals, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl, rfl, rfl⟩)
    (by
      intro c ar q t h cv hcv
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcv
      rcases h with h | ⟨x, hx, rfl, -, -⟩
      · exact apart_old cert n inj c ar q t h c' (Rc_mem hc')
      · -- distinct raw indices of the earlier stages and the recursors
        have idx := cert.fresh.1
        rw [constants_split] at idx
        have idx' : (((Fc p ++ Cc p) ++ Rc p).map (·.index)).Nodup := idx
        have idx'' : ((Fc p ++ Cc p).map (·.index) ++ (Rc p).map (·.index)).Nodup := by
          rw [← List.map_append]; exact idx'
        have disj := (List.nodup_append.mp idx'').2.2
        intro e
        have := inj _ _ e
        exact disj _ (List.mem_map_of_mem (f := (·.index)) hx) _
          (List.mem_map_of_mem (f := (·.index)) hc') this.symm)
    (by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      rw [recursorFormals_length]
      exact (cert.bounds.2 e he).1)
  have view : PublicCheck.ruleView src p =
      extendView (PublicCheck.ctorView src p) (recursorFormals p.original) (Rc p) := rfl
  rw [view]
  exact instRenamedLookups_of_typeLookup step3.1 step3.2 r hr

end Stages

/-! ## The actual stage environments -/

open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralPass (formerEnv)
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)

theorem declared_eq (n : Names) (p : PublicBlock) (s : ConLeche.Level) :
    (shapeAt n p s).members.map (·.declared) = FCV n p := by
  simp [shapeAt, FCV, Fc, formers_const, List.map_map, Function.comp_def]

theorem ctorGroups_eq (n : Names) (p : PublicBlock) (s : ConLeche.Level) :
    ((shapeAt n p s).ctorGroups.flatMap fun g => g.2.map (·.1)) = CCV n p := by
  simp [ConLeche.BlockShape.ctorGroups, shapeAt, CCV, Cc, ctors_const, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def, List.flatMap_def, List.map_flatten]

theorem recCVs_eq (n : Names) (p : PublicBlock) (s : ConLeche.Level) :
    (shapeAt n p s).recs.map (·.cvR) = RCV n p := by
  simp only [shapeAt, RCV, Rc, List.map_map, Function.comp_def]
  have := mapFst' (fun r : RecursorRecord => r.constant.translate n p.original.recFormals) p.recursors 0
  simpa [Function.comp_def] using this

section Concrete
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {src : PublicCheck.Sources before groups} {w : PublicCheck.Witness} {after : Context}
  (cert : PublicCheck.PublicCertificate roles groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = n.constant i)

theorem former_pushed (sort : ConLeche.Level) (isRec : Bool) :
    Pushed (formerEnv s.env (shapeAt n p w.sort) sort isRec) s.env (FCV n p) := by
  have h := pushed_inds ((shapeAt n p w.sort).withSort sort) isRec
    ((shapeAt n p w.sort).members.map (·.declared)) 0 s.env
  exact h.congr (fun cv => by rw [declared_eq])

theorem ctor_pushed (sort : ConLeche.Level) :
    Pushed (ctorEnv s.env (shapeAt n p w.sort) sort) s.env (FCV n p ++ CCV n p) := by
  have h1 := former_pushed n s (p := p) (w := w) sort (ConLeche.blockIsRec (shapeAt n p w.sort))
  have h2 := pushed_ctors ((shapeAt n p w.sort).withSort sort).nP
    ((shapeAt n p w.sort).withSort sort).ctorGroups (formerEnv s.env (shapeAt n p w.sort) sort
      (ConLeche.blockIsRec (shapeAt n p w.sort)))
  have h3 := h2.trans h1
  rw [show ((shapeAt n p w.sort).withSort sort).ctorGroups = (shapeAt n p w.sort).ctorGroups from rfl,
    ctorGroups_eq] at h3
  exact h3.congr (fun cv => by simp only [List.mem_append]; exact Or.comm)

include cert inj hr in
/-- **The former view reads the types of the former stage's environment.** -/
theorem formerView_lookups (sort : ConLeche.Level) (isRec : Bool) :
    InstRenamedLookups r (PublicCheck.formerView src p)
      (formerEnv s.env (shapeAt n p w.sort) sort isRec) :=
  formerView_pushed_stage cert n inj s r hr _ (former_pushed n s sort isRec)

include cert inj hr in
/-- **The constructor view reads the types of the constructors' environment.** -/
theorem ctorView_lookups (sort : ConLeche.Level) :
    InstRenamedLookups r (PublicCheck.ctorView src p) (ctorEnv s.env (shapeAt n p w.sort) sort) :=
  ctorView_pushed_stage cert n inj s r hr _ (ctor_pushed n s sort)

include cert inj hr in
/-- **The rule view reads the types of the rule-less recursors' environment.** -/
theorem ruleView_lookups (sort : ConLeche.Level) (Ms : List ConLeche.TargetMajor) (recCls : List Nat)
    (hlen : recCls.length = (shapeAt n p w.sort).recs.length) :
    InstRenamedLookups r (PublicCheck.ruleView src p)
      (ConLeche.classFeR ((shapeAt n p w.sort).withSort sort) Ms
        (((shapeAt n p w.sort).withSort sort).recs.map (·.cvR)) recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt n p w.sort) sort))).env := by
  have h3 := pushed_recs ((shapeAt n p w.sort).withSort sort) 
    ((((shapeAt n p w.sort).withSort sort).recs.map (·.cvR)).zip recCls |>.map fun (cv, c) =>
      (cv, (Ms.getD c default).nIdx)) 0 (ConLeche.mkFEnv (ctorEnv s.env (shapeAt n p w.sort) sort))
  have pushed3 : Pushed (ConLeche.classFeR ((shapeAt n p w.sort).withSort sort) Ms
        (((shapeAt n p w.sort).withSort sort).recs.map (·.cvR)) recCls
        (ConLeche.mkFEnv (ctorEnv s.env (shapeAt n p w.sort) sort))).env
      (ctorEnv s.env (shapeAt n p w.sort) sort) (RCV n p) := by
    unfold ConLeche.classFeR
    have e : ((((((shapeAt n p w.sort).withSort sort).recs.map (·.cvR)).zip recCls).map fun (cv, c) =>
        (cv, (Ms.getD c default).nIdx))).map (·.1) = RCV n p := by
      rw [List.map_map]
      have : ((((shapeAt n p w.sort).withSort sort).recs.map (·.cvR)).zip recCls).map Prod.fst =
          ((shapeAt n p w.sort).withSort sort).recs.map (·.cvR) := by
        rw [List.map_fst_zip]
        simp [hlen]
      simp only [Function.comp_def] at this ⊢
      rw [this]
      exact recCVs_eq n p w.sort
    rw [e] at h3
    exact h3
  exact ruleView_pushed_stage cert n inj s r hr _ _ (ctor_pushed n s sort) pushed3

end Concrete

end VLean.FamilySoundness.NestedStagedTypes
