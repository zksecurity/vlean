import Proof.Families.NestedRelaxedBundleAgreements
import Proof.Families.NestedSourceAliases
import Proof.Families.NestedSourceAvoid

/-!
# The source structural callbacks at the constructor, former and installed environments

The structural lookups consumed by the relaxed generator and selection bridges are relations between
the finite source view and the actual stage environment:

* `FamilyLookups r src.find? T.find?` (stored families and constructors have renamed target records),
  `ConstructorsResolve` and `QuotAvoid`, for the generator's rename (`pubGenWithData_rename`);
* `NatAvoid r view` and `AliasLookups r view T`, for the key selection's literal parameter pairs.

The source view, its prefix environment and the history give them at the prefix (`sources_familyLookups_of_history`,
`sources_constructorsResolve`, `sources_quotAvoid`, `sources_natAvoid`, `sources_aliasLookups`). The stage
views extend `src.environment` by type-only (theorem) entries and the generated view by theorem entries, so
they add no family, constructor or definition: their inductive and definition entries are the source's
(`extendView_find_ind`, `generatedView_find_ind`). The target stage environments keep the prefix's lookups
(`keeps_former`, `keeps_ctor`). So every relation lifts from the prefix to the stage view and the stage
environment (`familyLookups_keeps`, `aliasLookups_lift`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedStructuralAgreements
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
  VLean.TermAdmission VLean.TermAdmission.PublicRename
open VLean.Core.Families.Nested.PublicCheck (indexNames extendView typedEntry generatedView)
open VLean.FamilySoundness.NestedWalkContexts (FamilyLookups ConstructorsResolve)
open VLean.FamilySoundness.NestedLiteralWalkRename (QuotAvoid)
open VLean.FamilySoundness.NestedPublicRowsRename (NatAvoid AliasLookups renameBlockShape renameMemberShape renameRecShape)
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)
open VLean.FamilySoundness.NestedLiteralPass (formerEnv)
open ConLeche (mkFEnv)

/-! ## Views that add only theorem entries -/

theorem extendView_find_ind {view : ConLeche.Env} {ps : List ConLeche.Name} {cs : List Constant}
    {N : ConLeche.Name} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : (extendView view ps cs).find? N = some (.indInfo cv caps)) :
    view.find? N = some (.indInfo cv caps) := by
  change (view.consts ++ cs.map (typedEntry ps)).find? (fun x => x.name == N) = some _ at h
  rw [List.find?_append] at h
  cases old : view.consts.find? (fun x => x.name == N) with
  | some oldci =>
    rw [old] at h
    have same : oldci = .indInfo cv caps := Option.some.inj h
    subst same
    exact old
  | none =>
    rw [old] at h
    simp only [Option.none_or] at h
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨c, _, hc⟩ := List.mem_map.mp mem
    simp [typedEntry] at hc

theorem generatedView_find_ind {view : ConLeche.Env} {cvs : List ConLeche.ConstantVal}
    {N : ConLeche.Name} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : (generatedView view cvs).find? N = some (.indInfo cv caps)) :
    view.find? N = some (.indInfo cv caps) := by
  change (view.consts ++ cvs.map ConLeche.ConstantInfo.thmInfo).find? (fun x => x.name == N) = some _ at h
  rw [List.find?_append] at h
  cases old : view.consts.find? (fun x => x.name == N) with
  | some oldci =>
    rw [old] at h
    have same : oldci = .indInfo cv caps := Option.some.inj h
    subst same
    exact old
  | none =>
    rw [old] at h
    simp only [Option.none_or] at h
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨c, _, hc⟩ := List.mem_map.mp mem
    cases hc

/-- The inductive and definition entries of a view are those of an older view. -/
structure OldEntries (view view0 : ConLeche.Env) : Prop where
  ind : ∀ (C : ConLeche.Name) (cv : ConLeche.ConstantVal) (caps : ConLeche.IndCaps),
    view.find? C = some (.indInfo cv caps) → view0.find? C = some (.indInfo cv caps)
  defn : ∀ (C : ConLeche.Name) (cv : ConLeche.ConstantVal) (v : ConLeche.Expr)
    (hint : ConLeche.ReducibilityHint), view.find? C = some (.defnInfo cv v hint) →
    view0.find? C = some (.defnInfo cv v hint)

theorem OldEntries.refl (view : ConLeche.Env) : OldEntries view view := ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem OldEntries.extend (view : ConLeche.Env) (ps : List ConLeche.Name) (cs : List Constant) :
    OldEntries (extendView view ps cs) view :=
  ⟨fun _ _ _ h => extendView_find_ind h,
   fun _ _ _ _ h => VLean.FamilySoundness.NestedSpecializedSources.extendView_find_defn h⟩

theorem OldEntries.generated (view : ConLeche.Env) (cvs : List ConLeche.ConstantVal) :
    OldEntries (generatedView view cvs) view :=
  ⟨fun _ _ _ h => generatedView_find_ind h,
   fun _ _ _ _ h => VLean.FamilySoundness.NestedRelaxedBundleAgreements.generatedView_find_defn h⟩

theorem OldEntries.trans {a b c : ConLeche.Env} (h : OldEntries a b) (h' : OldEntries b c) : OldEntries a c :=
  ⟨fun C cv caps x => h'.ind C cv caps (h.ind C cv caps x),
   fun C cv v hint x => h'.defn C cv v hint (h.defn C cv v hint x)⟩

/-! ## The installed constructors under a renaming -/

theorem blockFormers_names (p : ConLeche.BlockShape) (isRec : Bool) :
    (ConLeche.blockFormers p isRec).map (·.name) = p.members.map (·.declared.name) := by
  unfold ConLeche.blockFormers
  rw [List.map_map]
  have : ((fun x : ConLeche.ConstantInfo => x.name) ∘ fun q : ConLeche.ConstantVal × Nat =>
      ConLeche.ConstantInfo.indInfo q.1 (ConLeche.blockCapsAt p q.2 isRec)) =
      (fun c : ConLeche.ConstantVal => c.name) ∘ Prod.fst := rfl
  rw [this, ← List.map_map, List.zipIdx_map_fst, List.map_map]
  rfl
theorem blockRecs_names (p : ConLeche.BlockShape) : ∀ L : List ConLeche.RecShape, (ConLeche.blockRecs p L).map (·.name) = L.map (·.cvR.name)
  | [] => rfl
  | rc :: rest => by
    simp only [ConLeche.blockRecs, List.map_cons]
    rw [blockRecs_names p rest]
    rfl
theorem blockCtors_rename (r : ConLeche.Name → ConLeche.Name) (sh : ConLeche.BlockShape) :
    ConLeche.blockCtors (renameBlockShape r sh) = (ConLeche.blockCtors sh).map (renameConstantInfo r id) := by
  unfold ConLeche.blockCtors ConLeche.BlockShape.ctorGroups
  simp only [renameBlockShape, List.map_map, List.map_flatMap, List.flatMap_map]
  congr 1
  funext a
  simp only [Function.comp_def, List.map_map, renameMemberShape, renameConstantInfo, renameConstantVal]

theorem blockFormers_mem (p : ConLeche.BlockShape) (isRec : Bool) {x : ConLeche.ConstantInfo} (h : x ∈ ConLeche.blockFormers p isRec) :
    ∃ cv caps, x = .indInfo cv caps := by
  unfold ConLeche.blockFormers at h
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact ⟨_, _, rfl⟩

theorem blockRecs_mem (p : ConLeche.BlockShape) : ∀ (L : List ConLeche.RecShape) {x : ConLeche.ConstantInfo}, x ∈ ConLeche.blockRecs p L →
    ∃ cv mI rP k rules, x = .recInfo cv mI rP k rules
  | [], x, h => nomatch h
  | rc :: rest, x, h => by
    simp only [ConLeche.blockRecs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, _, _, _, rfl⟩
    · exact blockRecs_mem p rest h

theorem find_none_iff_names {c : ConLeche.Name → ConLeche.Name} (inj : Function.Injective c) {A A' : List ConLeche.ConstantInfo}
    (h : A'.map (·.name) = (A.map (·.name)).map c) (n : ConLeche.Name) :
    A'.find? (fun x => x.name == c n) = none ↔ A.find? (fun x => x.name == n) = none := by
  rw [List.find?_eq_none, List.find?_eq_none]
  have key : (∃ x ∈ A', x.name = c n) ↔ (∃ x ∈ A, x.name = n) := by
    constructor
    · rintro ⟨x, hx, e⟩
      have : x.name ∈ A'.map (·.name) := List.mem_map_of_mem hx
      rw [h] at this
      obtain ⟨y, hy, e2⟩ := List.mem_map.mp this
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, hz, inj (e2.trans e)⟩
    · rintro ⟨x, hx, e⟩
      have : c x.name ∈ (A.map (·.name)).map c := List.mem_map_of_mem (List.mem_map_of_mem hx)
      rw [← h] at this
      obtain ⟨z, hz, e2⟩ := List.mem_map.mp this
      exact ⟨z, hz, by rw [e2, e]⟩
  constructor
  · intro H x hx hb
    simp only [beq_iff_eq] at hb
    obtain ⟨x', hx', e⟩ := key.mpr ⟨x, hx, hb⟩
    exact H x' hx' (by simp [e])
  · intro H x hx hb
    simp only [beq_iff_eq] at hb
    obtain ⟨z, hz, e⟩ := key.mp ⟨x, hx, hb⟩
    exact H z hz (by simp [e])

theorem renameCI_name (c : ConLeche.Name → ConLeche.Name) (x : ConLeche.ConstantInfo) :
    (renameConstantInfo c id x).name = c x.name := by cases x <;> rfl

theorem find_map_rename {c : ConLeche.Name → ConLeche.Name} (inj : Function.Injective c) (C : List ConLeche.ConstantInfo) (n : ConLeche.Name) :
    (C.map (renameConstantInfo c id)).find? (fun x => x.name == c n) =
      (C.find? (fun x => x.name == n)).map (renameConstantInfo c id) := by
  rw [List.find?_map]
  have : ((fun x : ConLeche.ConstantInfo => x.name == c n) ∘ renameConstantInfo c id) =
      fun x : ConLeche.ConstantInfo => x.name == n := by
    funext x
    simp only [Function.comp_apply, renameCI_name]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact inj.eq_iff
  rw [this]

theorem pushDelta_ctor_rename {c : ConLeche.Name → ConLeche.Name} (inj : Function.Injective c) (sh : ConLeche.BlockShape)
    (E E' : ConLeche.Env) (Q Q' : List ConLeche.ProjTable)
    (env_ctor : ∀ n cv np nf parent, E.find? n = some (.ctorInfo cv np nf parent) →
      E'.find? (c n) = some (.ctorInfo (renameConstantVal c id cv) np nf (c parent))) :
    ∀ n cv np nf parent, (E.pushDelta (ConLeche.blockConstants sh) Q).find? n = some (.ctorInfo cv np nf parent) →
      (E'.pushDelta (ConLeche.blockConstants (renameBlockShape c sh)) Q').find? (c n) =
        some (.ctorInfo (renameConstantVal c id cv) np nf (c parent)) := by
  intro n cv np nf parent h
  have hrecs : ((ConLeche.blockRecs (renameBlockShape c sh) (renameBlockShape c sh).recs).reverse).map (·.name) =
      (((ConLeche.blockRecs sh sh.recs).reverse).map (·.name)).map c := by
    rw [List.map_reverse, List.map_reverse, blockRecs_names, blockRecs_names]
    simp [renameBlockShape, renameRecShape, renameConstantVal, List.map_map, Function.comp_def]
  have hform : ((ConLeche.blockFormers (renameBlockShape c sh) (ConLeche.blockIsRec (renameBlockShape c sh))).reverse).map (·.name) =
      (((ConLeche.blockFormers sh (ConLeche.blockIsRec sh)).reverse).map (·.name)).map c := by
    rw [List.map_reverse, List.map_reverse, blockFormers_names, blockFormers_names]
    simp [renameBlockShape, renameMemberShape, renameConstantVal, List.map_map, Function.comp_def]
  have hctor : (ConLeche.blockCtors (renameBlockShape c sh)).reverse =
      (ConLeche.blockCtors sh).reverse.map (renameConstantInfo c id) := by
    rw [blockCtors_rename c sh, List.map_reverse]
  change ((ConLeche.blockConstants sh).reverse ++ E.consts).find? (fun x => x.name == n) = _ at h
  change ((ConLeche.blockConstants (renameBlockShape c sh)).reverse ++ E'.consts).find? (fun x => x.name == c n) = _
  simp only [ConLeche.blockConstants, List.reverse_append, List.append_assoc] at h ⊢
  rw [List.find?_append, List.find?_append, List.find?_append] at h
  rw [List.find?_append, List.find?_append, List.find?_append]
  cases hR : (ConLeche.blockRecs sh sh.recs).reverse.find? (fun x => x.name == n) with
  | some x =>
    rw [hR] at h
    simp only [Option.some_or, Option.some.injEq] at h
    obtain ⟨cv', mI, rP, k, rules, rfl⟩ := blockRecs_mem sh sh.recs (List.mem_reverse.mp (List.mem_of_find?_eq_some hR))
    cases h
  | none =>
    rw [hR] at h
    simp only [Option.none_or] at h
    have hR' := (find_none_iff_names inj hrecs n).mpr hR
    rw [hR']
    simp only [Option.none_or]
    cases hC : (ConLeche.blockCtors sh).reverse.find? (fun x => x.name == n) with
    | some x =>
      rw [hC] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      rw [hctor, find_map_rename inj, hC]
      simp [renameConstantInfo]
    | none =>
      rw [hC] at h
      simp only [Option.none_or] at h
      have hC' : (ConLeche.blockCtors (renameBlockShape c sh)).reverse.find? (fun x => x.name == c n) = none := by
        rw [hctor, find_map_rename inj, hC]; rfl
      rw [hC']
      simp only [Option.none_or]
      cases hF : (ConLeche.blockFormers sh (ConLeche.blockIsRec sh)).reverse.find? (fun x => x.name == n) with
      | some x =>
        rw [hF] at h
        simp only [Option.some_or, Option.some.injEq] at h
        obtain ⟨cv', caps, rfl⟩ := blockFormers_mem sh _ (List.mem_reverse.mp (List.mem_of_find?_eq_some hF))
        cases h
      | none =>
        rw [hF] at h
        simp only [Option.none_or] at h
        have hF' := (find_none_iff_names inj hform n).mpr hF
        rw [hF']
        simp only [Option.none_or]
        exact env_ctor n cv np nf parent h

/-! ## Lifting the relations -/

theorem familyLookups_keeps {c : ConLeche.Name → ConLeche.Name}
    {source t t' : ConLeche.Name → Option ConLeche.ConstantInfo} (h : FamilyLookups c source t)
    (keep : ∀ n ci, t n = some ci → t' n = some ci) : FamilyLookups c source t' where
  former := fun n cv caps hn => by
    obtain ⟨caps', hit, e1, e2, e3⟩ := h.former n cv caps hn
    exact ⟨caps', keep _ _ hit, e1, e2, e3⟩
  ctor := fun n cv np nf parent hn => keep _ _ (h.ctor n cv np nf parent hn)

theorem aliasLookups_lift {c : ConLeche.Name → ConLeche.Name} {view view0 env env' : ConLeche.Env}
    (old : OldEntries view view0) (h : AliasLookups c view0 env)
    (keep : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) : AliasLookups c view env' := by
  refine ⟨fun N cv e hint hn mono => ?_, fun C cv caps hn => ?_⟩
  · obtain ⟨cv', h', hit, a, b⟩ := h.1 N cv e hint (old.defn N cv e hint hn) mono
    exact ⟨cv', h', keep _ _ hit, a, b⟩
  · obtain ⟨cv', caps', hit, a, b⟩ := h.2 C cv caps (old.ind C cv caps hn)
    exact ⟨cv', caps', keep _ _ hit, a, b⟩

theorem natAvoid_lift {c : ConLeche.Name → ConLeche.Name} {view view0 : ConLeche.Env}
    (old : OldEntries view view0) (h : NatAvoid c view0) : NatAvoid c view :=
  fun C cv caps hn => h C cv caps (old.ind C cv caps hn)

/-! ## At the history -/

section History
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List Declaration} {Γ₀ before : Context} {groups : List SourceGroup}
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (src : PublicCheck.Sources before groups) (hg : groups = sourceGroups prior)
  (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base) (ready : s.NestedReady)
  (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i)

include previous src hg ready hr in
/-- **The family lookups of the source view in the prefix environment.** -/
theorem familyLookups_prefix : FamilyLookups r src.environment.find? s.env.find? :=
  VLean.FamilySoundness.NestedSourcesBridge.sources_familyLookups_of_history previous s ready src
    (fun g hgm => by rw [hg] at hgm; exact hgm) r hr

include previous src hg ready hr in
/-- **The alias lookups of the source view in the prefix environment.** -/
theorem aliasLookups_prefix : AliasLookups r src.environment s.env :=
  VLean.Core.Families.Nested.PublicCheck.sources_aliasLookups src s.agreements.environment r hr
    (familyLookups_prefix previous src hg base s ready r hr)

include full suffix src hg hr in
theorem natAvoid_prefix : NatAvoid r src.environment :=
  VLean.FamilySoundness.NestedSourceAvoid.sources_natAvoid full suffix src hg base r hr

include full suffix src hg hr in
theorem quotAvoid_prefix : QuotAvoid r src.environment.find? :=
  VLean.FamilySoundness.NestedSourceAvoid.sources_quotAvoid full suffix src hg base r hr


/-! ## At a stage environment keeping the prefix -/

include previous src hg ready hr in
/-- **The family lookups at any environment keeping the prefix's lookups.** -/
theorem familyLookups_stage {T : ConLeche.Env} (keep : Keeps s.env T) :
    FamilyLookups r src.environment.find? T.find? :=
  familyLookups_keeps (familyLookups_prefix previous src hg base s ready r hr) keep

include previous src hg ready hr in
/-- **The same, for the indexed environments** the generator reads (`mkFEnv`). -/
theorem familyLookups_stage_mk {T : ConLeche.Env} (keep : Keeps s.env T) :
    FamilyLookups r (mkFEnv src.environment).find? (mkFEnv T).find? := by
  rw [ConLeche.mkFEnv_find?_fun, ConLeche.mkFEnv_find?_fun]
  exact familyLookups_stage previous src hg base s ready r hr keep

include src in
theorem constructorsResolve_mk : ConstructorsResolve (mkFEnv src.environment).find? := by
  rw [ConLeche.mkFEnv_find?_fun]
  exact VLean.FamilySoundness.NestedSourcesBridge.sources_constructorsResolve src

include full suffix src hg hr in
theorem quotAvoid_mk : QuotAvoid r (mkFEnv src.environment).find? := by
  rw [ConLeche.mkFEnv_find?_fun]
  exact quotAvoid_prefix full suffix src hg base r hr

include previous src hg ready hr in
/-- **The alias lookups of an older view's entries, at a stage environment keeping the prefix.** -/
theorem aliasLookups_stage {view T : ConLeche.Env} (old : OldEntries view src.environment)
    (keep : Keeps s.env T) : AliasLookups r view T :=
  aliasLookups_lift old (aliasLookups_prefix previous src hg base s ready r hr) keep

include full suffix src hg hr in
theorem natAvoid_stage {view : ConLeche.Env} (old : OldEntries view src.environment) :
    NatAvoid r view :=
  natAvoid_lift old (natAvoid_prefix full suffix src hg base r hr)

include previous src hg ready hr in
/-- **The installed constructors' lookups.** A constructor stored by the source's installation of the
block (the source view pushed by `blockConstants` of the public shape) has the renamed record in the
target installation (the prefix environment pushed by `blockConstants` of the renamed shape); the tables are
irrelevant to lookups. The constructors of the old part are `FamilyLookups.ctor` at the prefix; the block's
own are the renamed constructor records, whose names are in the target list at the renamed names. -/
theorem installed_ctor_lookup (inj : Function.Injective r) (sh : ConLeche.BlockShape)
    (Q Q' : List ConLeche.ProjTable) :
    ∀ n cv np nf parent,
      (src.environment.pushDelta (ConLeche.blockConstants sh) Q).find? n =
        some (.ctorInfo cv np nf parent) →
      (s.env.pushDelta (ConLeche.blockConstants (renameBlockShape r sh)) Q').find? (r n) =
        some (.ctorInfo (renameConstantVal r id cv) np nf (r parent)) :=
  pushDelta_ctor_rename inj sh src.environment s.env Q Q' (fun n cv np nf parent h =>
    (familyLookups_prefix previous src hg base s ready r hr).ctor n cv np nf parent h)

end History

/-! ## The block's views -/

section Block
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List Declaration} {Γ₀ before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : Declaration.nested p ∈ xs) (hg : groups = sourceGroups prior)
  (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base) (ready : s.NestedReady)
  (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i)

theorem oldEntries_formerView : OldEntries (PublicCheck.formerView src p) src.environment :=
  OldEntries.extend _ _ _

theorem oldEntries_ctorView : OldEntries (PublicCheck.ctorView src p) src.environment :=
  OldEntries.extend _ _ _

theorem oldEntries_generatedView (cvs : List ConLeche.ConstantVal) :
    OldEntries (PublicCheck.generatedView (PublicCheck.ctorView src p) cvs) src.environment :=
  (OldEntries.generated _ _).trans oldEntries_ctorView

include cert previous src hg ready hr full seen in
/-- **The generator's structural lookups at the constructors' environment.** -/
theorem generator_family_ctor :
    FamilyLookups r (mkFEnv src.environment).find?
      (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort)).find? :=
  familyLookups_stage_mk previous src hg base s ready r hr (keeps_ctor cert full seen base s w.sort)

include cert previous src hg ready hr full seen in
/-- **The key selection's alias lookups of the constructors' view at the constructors' environment.** -/
theorem aliasLookups_ctorView :
    AliasLookups r (PublicCheck.ctorView src p) (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) :=
  aliasLookups_stage previous src hg base s ready r hr oldEntries_ctorView
    (keeps_ctor cert full seen base s w.sort)

include full suffix src hg hr in
/-- **The key selection's `Nat.zero` avoidance on the constructors' view.** -/
theorem natAvoid_ctorView : NatAvoid r (PublicCheck.ctorView (p := p) src) :=
  natAvoid_stage full suffix src hg base r hr oldEntries_ctorView

end Block

end VLean.FamilySoundness.NestedRelaxedStructuralAgreements
