import Proof.Families.NestedSourceView
import Proof.Families.NestedWalkContexts
import Proof.Families.NestedPublicLookups
import Proof.TermAdmission.PublicNestedModel
import Proof.TermAdmission.HistoryNames

/-!
# A finite named source environment from the raw history

The environment `sourceEnv n0 prior` lists one record per constant of the raw history, at the names
`n0.constant`, in the order of `historyEntries`. Formers and constructors of families and nested
blocks are exact `indInfo` / `ctorInfo` records (fixed formals `familyFormals`); every other constant
(points, quotients, recursors, nested auxiliaries) is a type-only `thmInfo` placeholder, which
`LiteralInfer` reads but `InertKind` excludes. No point value is kept, so block-free axiom-headed
whnf support is conservatively lost.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedSourceEnv
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.CoreSoundness VLean.TermAdmission
open VLean.FamilySoundness.NestedWalkContexts VLean.FamilySoundness.NestedSourceView
  VLean.TermAdmission.PublicRename

/-! ## The records -/

def cvOf (n0 : Names) (c arity : Nat) (t : Expr) : ConLeche.ConstantVal :=
  ⟨n0.constant c, familyFormals arity, term (declarationNames n0 (familyFormals arity)) id t⟩

def formerCaps (n0 : Names) (b : Block) (m : Member) : ConLeche.IndCaps :=
  { all := b.members.map (fun x => n0.constant x.former.index), nparams := b.numParams,
    nIdx := m.numIndices, ctors := m.ctors.map (fun x => n0.constant x.index) }

def entryRecord (n0 : Names) (b : Block) (e : Entry) : ConLeche.ConstantInfo :=
  let cv := cvOf n0 e.constant.index e.universes e.constant.type
  match e.position with
  | .former i =>
    match b.members[i]? with
    | some m => .indInfo cv (formerCaps n0 b m)
    | none => .thmInfo cv
  | .ctor i j =>
    match b.members[i]? with
    | some m =>
      match m.ctors[j]? with
      | some k => .ctorInfo cv b.numParams k.numFields (n0.constant m.former.index)
      | none => .thmInfo cv
    | none => .thmInfo cv
  | .recursor _ => .thmInfo cv

def quotArity : QuotientPackage.Part → Nat
  | .former => 1
  | .ctor => 1
  | .lift => 2
  | .ind => 1

def declRecords (n0 : Names) : Declaration → List ConLeche.ConstantInfo
  | .point d => [.thmInfo (cvOf n0 d.index d.universes d.type)]
  | .quotient q => [.thmInfo (cvOf n0 q.index (quotArity q.part)
      (QuotientPackage.template q.eqIndex q.former q.ctor q.part))]
  | .family b => b.entries.map (entryRecord n0 b)
  | .nested p => p.original.entries.map (entryRecord n0 p.original) ++
      p.auxiliary.map fun a => .thmInfo (cvOf n0 a.constant.index
        (p.original.numUniverses + p.original.large.toNat) a.constant.type)

def sourceRecords (n0 : Names) (prior : List Declaration) : List ConLeche.ConstantInfo :=
  prior.flatMap (declRecords n0)

def sourceEnv (n0 : Names) (prior : List Declaration) : ConLeche.Env :=
  ⟨sourceRecords n0 prior, []⟩

/-! ## Lookups in the list -/

theorem find_name {E : ConLeche.Env} {k : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (h : E.find? k = some ci) : ci.name = k := by
  have := List.find?_some h
  simpa using this

theorem find_mem {E : ConLeche.Env} {k : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (h : E.find? k = some ci) : ci ∈ E.consts := List.mem_of_find?_eq_some h

theorem find_of_nodup : ∀ (l : List ConLeche.ConstantInfo), (l.map ConLeche.ConstantInfo.name).Nodup →
    ∀ ci ∈ l, l.find? (·.name == ci.name) = some ci
  | [], _, _, h => nomatch h
  | x :: xs, nd, ci, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with rfl | tail
    · simp
    · have ne : x.name ≠ ci.name := fun eq => nd.1 (eq ▸ List.mem_map_of_mem tail)
      have hne : (x.name == ci.name) = false := by simpa using ne
      rw [List.find?_cons, hne]
      exact find_of_nodup xs nd.2 ci tail

/-! ## Entries of a block -/

theorem entry_cases {b : Block} {e : Entry} (h : e ∈ b.entries) :
    (∃ i m, b.members[i]? = some m ∧ e = ⟨m.former, .former i, b.numUniverses⟩) ∨
    (∃ i j m k, b.members[i]? = some m ∧ m.ctors[j]? = some k ∧
      e = ⟨k.toConstant, .ctor i j, b.numUniverses⟩) ∨
    (∃ i m, b.members[i]? = some m ∧
      e = ⟨m.recursor, .recursor i, b.numUniverses + b.large.toNat⟩) := by
  unfold Block.entries at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · left
      obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp h
      exact ⟨i, m, List.mk_mem_zipIdx_iff_getElem?.mp hm, rfl⟩
    · right; left
      obtain ⟨⟨m, i⟩, hm, hk⟩ := List.mem_flatMap.mp h
      simp only [List.mem_map] at hk
      obtain ⟨⟨k, j⟩, hk, rfl⟩ := hk
      exact ⟨i, j, m, k, List.mk_mem_zipIdx_iff_getElem?.mp hm,
        List.mk_mem_zipIdx_iff_getElem?.mp hk, rfl⟩
  · right; right
    obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨i, m, List.mk_mem_zipIdx_iff_getElem?.mp hm, rfl⟩

theorem former_entry {b : Block} {i : Nat} {m : Member} (hm : b.members[i]? = some m) :
    (⟨m.former, .former i, b.numUniverses⟩ : Entry) ∈ b.entries :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, rfl⟩))

theorem ctor_constructors {b : Block} {i j : Nat} {m : Member} {k : Constructor}
    (hm : b.members[i]? = some m) (hk : m.ctors[j]? = some k) :
    (⟨k.toConstant, .ctor i j, b.numUniverses⟩ : Entry) ∈ b.constructors :=
  List.mem_flatMap.mpr
    ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, List.mem_map.mpr
      ⟨(k, j), List.mk_mem_zipIdx_iff_getElem?.mpr hk, rfl⟩⟩

theorem ctor_entry {b : Block} {i j : Nat} {m : Member} {k : Constructor}
    (hm : b.members[i]? = some m) (hk : m.ctors[j]? = some k) :
    (⟨k.toConstant, .ctor i j, b.numUniverses⟩ : Entry) ∈ b.entries :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, List.mem_map.mpr
      ⟨(k, j), List.mk_mem_zipIdx_iff_getElem?.mpr hk, rfl⟩⟩))

theorem rec_entry {b : Block} {i : Nat} {m : Member} (hm : b.members[i]? = some m) :
    (⟨m.recursor, .recursor i, b.numUniverses + b.large.toNat⟩ : Entry) ∈ b.entries :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, rfl⟩)

theorem entryRecord_cv (n0 : Names) (b : Block) (e : Entry) :
    (entryRecord n0 b e).toConstantVal = cvOf n0 e.constant.index e.universes e.constant.type := by
  unfold entryRecord
  rcases e with ⟨c, pos, u⟩
  rcases pos with i | ⟨i, j⟩ | i
  · dsimp only; rcases b.members[i]? with _ | m <;> rfl
  · dsimp only
    rcases b.members[i]? with _ | m
    · rfl
    · dsimp only; rcases m.ctors[j]? with _ | k <;> rfl
  · rfl

theorem entryRecord_name (n0 : Names) (b : Block) (e : Entry) :
    (entryRecord n0 b e).name = n0.constant e.constant.index := by
  have := entryRecord_cv n0 b e
  unfold ConLeche.ConstantInfo.name
  rw [this]; rfl

theorem declRecords_names (n0 : Names) (d : Declaration) :
    (declRecords n0 d).map ConLeche.ConstantInfo.name = d.constants.map (fun x => n0.constant x.1) := by
  cases d with
  | point d => rfl
  | quotient q => rfl
  | family b =>
    simp only [declRecords, Declaration.constants, List.map_map, Function.comp_def]
    exact List.map_congr_left (fun e _ => entryRecord_name n0 b e)
  | nested p =>
    simp only [declRecords, Declaration.constants, Nested.PublicBlock.constants, List.map_append,
      List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left (fun e _ => entryRecord_name n0 p.original e)

theorem sourceRecords_names (n0 : Names) (ds : List Declaration) :
    (sourceRecords n0 ds).map ConLeche.ConstantInfo.name =
      (historyEntries ds).map (fun x => n0.constant x.1) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [sourceRecords, historyEntries, List.flatMap_cons, List.map_append] at ih ⊢
    rw [declRecords_names, ih]

theorem sourceRecords_nodup (n0 : Names) (inj : ∀ i j, n0.constant i = n0.constant j → i = j)
    {ds Γ} (h : Admits ds Γ) :
    ((sourceRecords n0 ds).map ConLeche.ConstantInfo.name).Nodup := by
  rw [sourceRecords_names]
  have : (fun x : Nat × ConLeche.Name => n0.constant x.1) = n0.constant ∘ Prod.fst := rfl
  rw [this, ← List.map_map]
  exact List.Pairwise.map n0.constant (fun i j hne hc => hne (inj i j hc)) (indicesDistinct h)

/-! ## Every record is a published, bounded raw type -/

def RecordOK (n0 : Names) (Γ : Context) (ci : ConLeche.ConstantInfo) : Prop :=
  ∃ c u t q, ci.toConstantVal = cvOf n0 c u t ∧ Γ.1.constType c u t q ∧ exprLpb t ≤ u ∧ t.fvb = 0

theorem RecordOK.mono {n0 : Names} {Γ Γ' : Context} {ci : ConLeche.ConstantInfo}
    (le : ∀ c u t q, Γ.1.constType c u t q → Γ'.1.constType c u t q) (h : RecordOK n0 Γ ci) :
    RecordOK n0 Γ' ci := by
  obtain ⟨c, u, t, q, cv, ty, lpb, fvb⟩ := h
  exact ⟨c, u, t, q, cv, le _ _ _ _ ty, lpb, fvb⟩

def EntryOK (Γ : Context) (e : Entry) : Prop :=
  (∃ q, Γ.1.constType e.constant.index e.universes e.constant.type q) ∧
    exprLpb e.constant.type ≤ e.universes ∧ e.constant.type.fvb = 0

theorem entryRecord_ok (n0 : Names) (b : Block) {Γ : Context} {e : Entry} (h : EntryOK Γ e) :
    RecordOK n0 Γ (entryRecord n0 b e) := by
  obtain ⟨⟨q, ty⟩, lpb, fvb⟩ := h
  exact ⟨_, _, _, q, entryRecord_cv n0 b e, ty, lpb, fvb⟩

theorem familyTypes {roles ann before b after} (step : FamilyStep roles ann before b after) :
    ∀ e ∈ b.entries, Closed e.universes e.constant.type := by
  cases step with
  | nonrecursive m h _ _ _ ty rhs | recursive m h _ _ _ ty rhs => exact ty
  | «mutual» _ _ _ _ _ ty rhs => exact ty
  | empty m h _ _ _ ty => exact ty
  | direct m h _ _ _ ty | directRecursive m h _ _ _ ty => exact ty

theorem published_le {roles : Roles} {Γ : Context} {b : Block} :
    ∀ c u t q, Γ.1.constType c u t q → (published roles Γ b).1.constType c u t q :=
  fun _ _ _ _ h => Or.inl h

theorem published_entry {roles : Roles} {Γ : Context} {b : Block} {e : Entry} (he : e ∈ b.entries) :
    (published roles Γ b).1.constType e.constant.index e.universes e.constant.type 0 :=
  Or.inr ⟨e, he, rfl, rfl, rfl⟩

theorem history_ok (n0 : Names) {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) :
    ∀ ci ∈ sourceRecords n0 ds, RecordOK n0 Γ ci := by
  induction h with
  | empty => intro ci hci; simp [sourceRecords] at hci
  | @point prior before after d previous names step ih =>
    intro ci hci
    have hci : ci ∈ declRecords n0 (.point d) ++ sourceRecords n0 prior := by
      simpa [sourceRecords, List.flatMap_cons] using hci
    cases step with
    | admit fresh authentic closed u formation body prop =>
      rcases List.mem_append.mp hci with new | old
      · simp only [declRecords, List.mem_singleton] at new
        subst new
        exact ⟨d.index, d.universes, d.type, 0, rfl, Or.inr ⟨rfl, rfl, rfl⟩, closed.2.2, closed.1⟩
      · exact (ih ci old).mono fun _ _ _ _ h => Or.inl h
  | @quotient prior before after d previous names step ih =>
    intro ci hci
    have hci : ci ∈ declRecords n0 (.quotient d) ++ sourceRecords n0 prior := by
      simpa [sourceRecords, List.flatMap_cons] using hci
    cases step with
    | admit fresh inductiveType eqName eqTypeRead former ctor typeChecks liftCtor =>
      rcases List.mem_append.mp hci with new | old
      · simp only [declRecords, List.mem_singleton] at new
        subst new
        refine ⟨d.index, quotArity d.part, _, 0, rfl, Or.inr ⟨rfl, ?_, rfl⟩, ?_, ?_⟩
        · cases d.part <;> rfl
        · cases d.part <;> simp [QuotientPackage.template, QuotientPackage.TemplateSyntax.bindCarrierAndRelation,
            QuotientPackage.TemplateSyntax.carrierSort, QuotientPackage.TemplateSyntax.eliminatorSort,
            QuotientPackage.TemplateSyntax.relation, QuotientPackage.TemplateSyntax.product,
            QuotientPackage.TemplateSyntax.prop, QuotientPackage.TemplateSyntax.boundVar,
            QuotientPackage.TemplateSyntax.applyTerm, QuotientPackage.TemplateSyntax.quotientAt,
            QuotientPackage.TemplateSyntax.respects, quotArity, exprLpb, lpb]
        · cases d.part <;> simp [QuotientPackage.template, QuotientPackage.TemplateSyntax.bindCarrierAndRelation,
            QuotientPackage.TemplateSyntax.carrierSort, QuotientPackage.TemplateSyntax.eliminatorSort,
            QuotientPackage.TemplateSyntax.relation, QuotientPackage.TemplateSyntax.product,
            QuotientPackage.TemplateSyntax.prop, QuotientPackage.TemplateSyntax.boundVar,
            QuotientPackage.TemplateSyntax.applyTerm, QuotientPackage.TemplateSyntax.quotientAt,
            QuotientPackage.TemplateSyntax.respects, Expr.fvb]
      · exact (ih ci old).mono fun _ _ _ _ h => Or.inl h
  | @family prior before after b previous fresh names authentic step ih =>
    intro ci hci
    have hci : ci ∈ declRecords n0 (.family b) ++ sourceRecords n0 prior := by
      simpa [sourceRecords, List.flatMap_cons] using hci
    have res := familyResult step
    subst res
    rcases List.mem_append.mp hci with new | old
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp new
      have cl := familyTypes step e he
      exact entryRecord_ok n0 b ⟨⟨0, published_entry he⟩, cl.2.2, cl.1⟩
    · exact (ih ci old).mono (fun _ _ _ _ h => published_le _ _ _ _ h)
  | @nested prior after p c shadow layout aux previous sources names priv auth step ih =>
    intro ci hci
    have hci : ci ∈ declRecords n0 (.nested p) ++ sourceRecords n0 prior := by
      simpa [sourceRecords, List.flatMap_cons] using hci
    have res := step.publication
    subst res
    rcases List.mem_append.mp hci with new | old
    · rcases List.mem_append.mp new with orig | aux'
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
        refine entryRecord_ok n0 p.original ⟨⟨0, ?_⟩, ?_⟩
        · exact (FamilySoundness.NestedPublicLookups.published_constType p _ _ _ _ _ _).mpr
            (Or.inr (Or.inl ⟨e, he, rfl, rfl, rfl⟩))
        · have hb : ∀ e ∈ p.original.entries,
              exprLpb e.constant.type ≤ e.universes ∧ e.constant.type.fvb = 0 := by
            intro e he
            rcases entry_cases he with ⟨i, m, hm, rfl⟩ | ⟨i, j, m, k, hm, hk, rfl⟩ | ⟨i, m, hm, rfl⟩
            · have := (step.formers m (List.mem_of_getElem? hm)).2.1
              exact ⟨this.2.2.1, this.2.1⟩
            · have := (step.constructors _ (ctor_constructors hm hk)).1
              exact ⟨this.2.2.1, this.2.1⟩
            · have := (step.recursors ⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index, k.numFields, k.rhs⟩⟩
                (List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_of_getElem? hm, rfl⟩))).1
              exact ⟨this.2.2.1, this.2.1⟩
          exact hb e he
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp aux'
        have syn := ((step.recursors a (List.mem_append_right _ ha)).1)
        exact ⟨a.constant.index, _, a.constant.type, 0, rfl,
          (FamilySoundness.NestedPublicLookups.published_constType p _ _ _ _ _ _).mpr
            (Or.inr (Or.inr ⟨a, ha, rfl, rfl, rfl⟩)), syn.2.2.1, syn.2.1⟩
    · exact (ih ci old).mono fun c u t q h =>
        (FamilySoundness.NestedPublicLookups.published_constType p _ _ _ _ _ _).mpr (Or.inl h)

/-! ## (a) The source view -/

theorem formals_nodup (k : Nat) : (familyFormals k).Nodup :=
  List.Pairwise.map (fun i => ConLeche.Name.num .anonymous i)
    (fun a b h e => h (by simpa using e)) List.nodup_range

theorem formals_length (k : Nat) : (familyFormals k).length = k := by simp [familyFormals]

theorem sourceView (n0 : Names) {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) :
    SourceView Γ.1 n0 (sourceEnv n0 ds) := by
  intro key ci hfind
  have mem : ci ∈ sourceRecords n0 ds := find_mem hfind
  have name := find_name hfind
  obtain ⟨c, u, t, q, cv, ty, lpb, fvb⟩ := history_ok n0 h ci mem
  have nm : key = n0.constant c := by
    rw [← name]; unfold ConLeche.ConstantInfo.name; rw [cv]; rfl
  refine ⟨c, u, q, t, nm, ty, ?_, ?_, ?_, lpb, fvb⟩
  · rw [cv]; exact formals_nodup u
  · rw [cv]; exact formals_length u
  · rw [cv]; rfl

/-! ## Where a record comes from -/

/-- The block `b` is a family of the history or the original of one of its nested blocks. -/
def Origin (ds : List Declaration) (b : Block) : Prop :=
  Declaration.family b ∈ ds ∨ ∃ p, Declaration.nested p ∈ ds ∧ p.original = b

theorem find_source (n0 : Names) (ds : List Declaration) (k : ConLeche.Name) :
    (sourceEnv n0 ds).find? k = (sourceRecords n0 ds).find? (·.name == k) := rfl

theorem record_mem_of_origin (n0 : Names) {ds : List Declaration} {b : Block}
    (o : Origin ds b) {e : Entry} (he : e ∈ b.entries) :
    entryRecord n0 b e ∈ sourceRecords n0 ds := by
  rcases o with fam | ⟨p, mem, rfl⟩
  · exact List.mem_flatMap.mpr ⟨_, fam, List.mem_map_of_mem he⟩
  · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_append_left _ (List.mem_map_of_mem he)⟩

theorem mem_records (n0 : Names) {ds : List Declaration} {ci : ConLeche.ConstantInfo}
    (h : ci ∈ sourceRecords n0 ds) :
    (∃ b e, Origin ds b ∧ e ∈ b.entries ∧ ci = entryRecord n0 b e) ∨ ∃ cv, ci = .thmInfo cv := by
  obtain ⟨d, hd, hci⟩ := List.mem_flatMap.mp h
  cases d with
  | point d =>
    right
    simp only [declRecords, List.mem_singleton] at hci
    exact ⟨_, hci⟩
  | quotient q =>
    right
    simp only [declRecords, List.mem_singleton] at hci
    exact ⟨_, hci⟩
  | family b =>
    left
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hci
    exact ⟨b, e, Or.inl hd, he, rfl⟩
  | nested p =>
    simp only [declRecords, List.mem_append] at hci
    rcases hci with hci | hci
    · left
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hci
      exact ⟨p.original, e, Or.inr ⟨p, hd, rfl⟩, he, rfl⟩
    · right
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hci
      exact ⟨_, rfl⟩

theorem entryRecord_former (n0 : Names) (b : Block) {i : Nat} {m : Member}
    (hm : b.members[i]? = some m) :
    entryRecord n0 b ⟨m.former, .former i, b.numUniverses⟩ =
      .indInfo (cvOf n0 m.former.index b.numUniverses m.former.type) (formerCaps n0 b m) := by
  simp [entryRecord, hm]

theorem entryRecord_ctor (n0 : Names) (b : Block) {i j : Nat} {m : Member} {k : Constructor}
    (hm : b.members[i]? = some m) (hk : m.ctors[j]? = some k) :
    entryRecord n0 b ⟨k.toConstant, .ctor i j, b.numUniverses⟩ =
      .ctorInfo (cvOf n0 k.index b.numUniverses k.type) b.numParams k.numFields
        (n0.constant m.former.index) := by
  simp [entryRecord, hm, hk]

theorem entryRecord_rec (n0 : Names) (b : Block) (i : Nat) (m : Member) :
    entryRecord n0 b ⟨m.recursor, .recursor i, b.numUniverses + b.large.toNat⟩ =
      .thmInfo (cvOf n0 m.recursor.index (b.numUniverses + b.large.toNat) m.recursor.type) := by
  simp [entryRecord]

theorem source_former (n0 : Names) {ds : List Declaration} {ci : ConLeche.ConstantInfo}
    (h : ci ∈ sourceRecords n0 ds) {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (eq : ci = .indInfo cv caps) :
    ∃ (b : Block) (i : Nat) (m : Member), Origin ds b ∧ b.members[i]? = some m ∧
      cv = cvOf n0 m.former.index b.numUniverses m.former.type ∧ caps = formerCaps n0 b m := by
  subst eq
  rcases mem_records n0 h with ⟨b, e, o, he, eq⟩ | ⟨cv', eq⟩
  · rcases entry_cases he with ⟨i, m, hm, rfl⟩ | ⟨i, j, m, k, hm, hk, rfl⟩ | ⟨i, m, hm, rfl⟩
    · rw [entryRecord_former n0 b hm] at eq
      cases eq
      exact ⟨b, i, m, o, hm, rfl, rfl⟩
    · rw [entryRecord_ctor n0 b hm hk] at eq; cases eq
    · rw [entryRecord_rec n0 b i m] at eq; cases eq
  · cases eq

theorem source_ctor (n0 : Names) {ds : List Declaration} {ci : ConLeche.ConstantInfo}
    (h : ci ∈ sourceRecords n0 ds) {cv : ConLeche.ConstantVal} {np nf : Nat} {parent : ConLeche.Name}
    (eq : ci = .ctorInfo cv np nf parent) :
    ∃ (b : Block) (i j : Nat) (m : Member) (k : Constructor), Origin ds b ∧ b.members[i]? = some m ∧ m.ctors[j]? = some k ∧
      cv = cvOf n0 k.index b.numUniverses k.type ∧ np = b.numParams ∧ nf = k.numFields ∧
      parent = n0.constant m.former.index := by
  subst eq
  rcases mem_records n0 h with ⟨b, e, o, he, eq⟩ | ⟨cv', eq⟩
  · rcases entry_cases he with ⟨i, m, hm, rfl⟩ | ⟨i, j, m, k, hm, hk, rfl⟩ | ⟨i, m, hm, rfl⟩
    · rw [entryRecord_former n0 b hm] at eq; cases eq
    · rw [entryRecord_ctor n0 b hm hk] at eq
      cases eq
      exact ⟨b, i, j, m, k, o, hm, hk, rfl, rfl, rfl, rfl⟩
    · rw [entryRecord_rec n0 b i m] at eq; cases eq
  · cases eq

/-! ## (b) The constructors resolve -/

theorem constructorsResolve (n0 : Names) (inj : ∀ i j, n0.constant i = n0.constant j → i = j)
    {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) :
    ConstructorsResolve (sourceEnv n0 ds).find? := by
  intro key cv caps hfind k hk
  have mem := find_mem hfind
  obtain ⟨b, i, m, o, hm, -, rfl⟩ := source_former n0 mem rfl
  simp only [formerCaps, List.mem_map] at hk
  obtain ⟨c, hc, rfl⟩ := hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  have recd := record_mem_of_origin n0 o (ctor_entry hm hj)
  rw [entryRecord_ctor n0 b hm hj] at recd
  refine ⟨cvOf n0 c.index b.numUniverses c.type, b.numParams, c.numFields,
    n0.constant m.former.index, ?_⟩
  rw [find_source]
  exact find_of_nodup _ (sourceRecords_nodup n0 inj h) _ recd

/-! ## (c) Transport of the family lookups -/

/-- The stored formers and constructors of a block, as read by the positivity walk. -/
structure BlockStored (n : Names) (E : ConLeche.Env) (b : Block) : Prop where
  former : ∀ (i : Nat) (m : Member), b.members[i]? = some m →
    ∃ cv caps, E.find? (n.constant m.former.index) = some (.indInfo cv caps) ∧
      cv.levelParams = familyFormals b.numUniverses ∧
      cv.type = term (declarationNames n cv.levelParams) id m.former.type ∧
      caps.all = b.members.map (fun x => n.constant x.former.index) ∧
      caps.nparams = b.numParams ∧ caps.ctors = m.ctors.map (fun x => n.constant x.index)
  ctor : ∀ (i j : Nat) (m : Member) (k : Constructor), b.members[i]? = some m → m.ctors[j]? = some k →
    ∃ cv np nf parent, E.find? (n.constant k.index) = some (.ctorInfo cv np nf parent) ∧
      cv.levelParams = familyFormals b.numUniverses ∧
      cv.type = term (declarationNames n cv.levelParams) id k.type ∧
      np = b.numParams ∧ nf = k.numFields ∧ parent = n.constant m.former.index

theorem BlockStored.of_nested {n : Names} {E : ConLeche.Env} {p : Nested.PublicBlock}
    (s : StoredNested n E p) : BlockStored n E p.original where
  former i m hm := by
    obtain ⟨cv, caps, hit, -, -, ty, lp, all, np, ctors⟩ := s.formers i m hm
    exact ⟨cv, caps, hit, lp, ty, all, np, ctors⟩
  ctor i j m k hm hk := by
    obtain ⟨cv, np, nf, parent, hit, -, -, ty, lp, hnp, hnf, hpar⟩ := s.constructors i j m k hm hk
    exact ⟨cv, np, nf, parent, hit, lp, ty, hnp, hnf, hpar⟩

theorem BlockStored.of_family {n : Names} {E : ConLeche.Env} {b : Block}
    (st : StoresFamily n E b) : BlockStored n E b where
  former i m hm := by
    obtain ⟨ci, hit, -, -, ty, lp, rest⟩ := st _ (former_entry hm)
    cases ci with
    | indInfo cv caps =>
      obtain ⟨m', hm', all, np, -, -, ctors⟩ := rest
      obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hm)
      exact ⟨cv, caps, hit, lp, ty, all, np, ctors⟩
    | _ => exact rest.elim
  ctor i j m k hm hk := by
    obtain ⟨ci, hit, -, -, ty, lp, rest⟩ := st _ (ctor_entry hm hk)
    cases ci with
    | ctorInfo cv np nf parent =>
      obtain ⟨m', k', hm', hk', hnp, hnf, hpar⟩ := rest
      obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hm)
      obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
      exact ⟨cv, np, nf, parent, hit, lp, ty, hnp, hnf, hpar⟩
    | _ => exact rest.elim

theorem BlockStored.of_origin {V : Type _} [ConLeche.SetTheory V] {ds : List Declaration}
    {Γ : Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V ds Γ n a base) (ready : s.NestedReady) {b : Block} (o : Origin ds b) :
    BlockStored n s.env b := by
  rcases o with fam | ⟨p, mem, rfl⟩
  · exact .of_family (s.interprets.2.2.1 b fam)
  · exact .of_nested (ready p mem).1

theorem rename_term (r : ConLeche.Name → ConLeche.Name) (n0 n : Names)
    (hr : ∀ c, r (n0.constant c) = n.constant c) (ps : List ConLeche.Name) (t : Expr) :
    renameExpr r id (term (declarationNames n0 ps) id t) = term (declarationNames n ps) id t := by
  have within (t : Expr) : References (fun _ => True) t := by
    induction t <;> simp_all [References]
  exact renameTranslatedTerm (a := declarationNames n0 ps) (b := declarationNames n ps)
    (P := fun _ => True) (fun i _ => hr i) (fun i => rfl) id (within t)

theorem rename_cvOf (r : ConLeche.Name → ConLeche.Name) (n0 n : Names)
    (hr : ∀ c, r (n0.constant c) = n.constant c) {E : ConLeche.Env} {c u : Nat} {t : Expr}
    {ci : ConLeche.ConstantInfo} {cv' : ConLeche.ConstantVal} (hci : ci.toConstantVal = cv')
    (hfind : E.find? (n.constant c) = some ci)
    (lp : cv'.levelParams = familyFormals u)
    (ty : cv'.type = term (declarationNames n cv'.levelParams) id t) :
    renameConstantVal r id (cvOf n0 c u t) = cv' := by
  have nm : cv'.name = n.constant c := by
    rw [← hci]; exact find_name hfind
  obtain ⟨nm', lp', ty'⟩ := cv'
  simp only at nm lp ty
  subst nm lp
  simp [renameConstantVal, cvOf, hr, rename_term r n0 n hr, ty]

/-- **(c)** The source family lookups transport to the actual environment of the history model,
along any renaming that sends the raw source names to the target's. -/
theorem familyLookups {V : Type _} [ConLeche.SetTheory V] {ds : List Declaration}
    {Γ : Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V ds Γ n a base) (ready : s.NestedReady) (n0 : Names)
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ c, r (n0.constant c) = n.constant c) :
    FamilyLookups r (sourceEnv n0 ds).find? s.env.find? where
  former key cv caps hfind := by
    have mem := find_mem hfind
    have name := find_name hfind
    obtain ⟨b, i, m, o, hm, rfl, rfl⟩ := source_former n0 mem rfl
    have nm : key = n0.constant m.former.index := by
      rw [← name]; rfl
    subst nm
    obtain ⟨cv', caps', hit, lp, ty, all, np, ctors⟩ := (BlockStored.of_origin s ready o).former i m hm
    rw [hr]
    refine ⟨caps', ?_, ?_, ?_, ?_⟩
    · rw [rename_cvOf r n0 n hr (E := s.env) (c := m.former.index) (u := b.numUniverses)
        (t := m.former.type) (ci := .indInfo cv' caps') rfl hit lp ty]
      exact hit
    · simp only [formerCaps, all, List.map_map, Function.comp_def, hr]
    · simp only [formerCaps, ctors, List.map_map, Function.comp_def, hr]
    · simp only [formerCaps, np]
  ctor key cv np nf parent hfind := by
    have mem := find_mem hfind
    have name := find_name hfind
    obtain ⟨b, i, j, m, k, o, hm, hk, rfl, rfl, rfl, rfl⟩ := source_ctor n0 mem rfl
    have nm : key = n0.constant k.index := by
      rw [← name]; rfl
    subst nm
    obtain ⟨cv', np', nf', parent', hit, lp, ty, hnp, hnf, hpar⟩ :=
      (BlockStored.of_origin s ready o).ctor i j m k hm hk
    subst hnp hnf hpar
    rw [hr k.index, hr m.former.index,
      rename_cvOf r n0 n hr (E := s.env) (c := k.index) (u := b.numUniverses)
        (t := k.type) (ci := .ctorInfo cv' b.numParams k.numFields (n.constant m.former.index))
        rfl hit lp ty]
    exact hit

end VLean.FamilySoundness.NestedSourceEnv
