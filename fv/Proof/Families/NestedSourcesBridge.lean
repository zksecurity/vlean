import Proof.Families.NestedSourceView
import Proof.Families.NestedWalkContexts
import Proof.Families.NestedSourceEnv
import Proof.Families.NestedPublicLookups
import Proof.TermAdmission.Ownership
import Proof.TermAdmission.HistoryNames
import Proof.TermAdmission.Semantics
import Proof.TermAdmission.PublicNestedModel
import Spec.Rules.Families.NestedSources

/-!
# The finite source table against the history

A `Sources before groups` table is read as raw slot data. This module shows, for tables whose groups
are groups of the earlier history:

* `SourceView`: every record is a published raw type (the table's own validity);
* `ConstructorsResolve`: every family record's constructors are table records (completeness and
  distinct slots);
* `FamilyLookups r`: under a constant map sending the positional name of each slot to the history's
  name, the table's family and constructor records correspond to the stored records, on the
  fields the positivity walk consumes. The constructors' field counts agree because the public
  context carries one `ctorData` per slot: that function is proved here from the history.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSourcesBridge
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.Core.Families.Nested.PublicCheck VLean.TermAdmission VLean.CoreSoundness
open VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedWalkContexts

/-! ## The public constructor data of a reachable context -/

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, nd, x, y, hx, hy, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (h ▸ List.mem_map_of_mem hy') nd.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (h ▸ List.mem_map_of_mem hx') nd.1
      · exact nodup_map_inj f nd.2 hx' hy' h

/-- The block's entries have distinct indices, so a constructor is determined by its index. -/
theorem block_ctor_unique {b : Block} (hnd : (b.entries.map (·.constant.index)).Nodup)
    {m m' : Member} (hm : m ∈ b.members) (hm' : m' ∈ b.members) {d d' : Constructor}
    (hd : d ∈ m.ctors) (hd' : d' ∈ m'.ctors) (h : d.index = d'.index) : d = d' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp hm'
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hd'
  have e1 := ctor_entry hi hj
  have e2 := ctor_entry hi' hj'
  have := nodup_map_inj _ hnd e1 e2 h
  simp only [Entry.mk.injEq] at this
  obtain ⟨hc, hp, -⟩ := this
  simp only [Position.ctor.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  rw [hi] at hi'
  obtain rfl := Option.some.inj hi'
  rw [hj] at hj'
  exact Option.some.inj hj'

theorem family_entries_nodup {roles ann before b after} (step : FamilyStep roles ann before b after) :
    (b.entries.map (·.constant.index)).Nodup := by
  cases step <;> assumption

theorem nested_entries_nodup {roles ann c p shadow layout aux after}
    (step : Certificate roles ann c p shadow layout aux after) :
    (p.original.entries.map (·.constant.index)).Nodup := by
  have ids : ((p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)) ++
      c.hidden).Nodup := by simpa only [List.append_assoc] using step.fresh.1
  exact (List.nodup_append.mp (List.nodup_append.mp ids).1).1

/-- What a reachable context says about constructor data. -/
def CtorOK (xs : List Declaration) (Γ : Context) : Prop :=
  (∀ k np nf q np' nf' q', Γ.2.ctorData k np nf q → Γ.2.ctorData k np' nf' q' →
    np = np' ∧ nf = nf') ∧
  (∀ b, Declaration.family b ∈ xs → ∀ m ∈ b.members, ∀ d ∈ m.ctors, ∀ q,
    Γ.2.ctorData d.index b.numParams d.numFields q) ∧
  (∀ p : PublicBlock, Declaration.nested p ∈ xs → ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ q,
    Γ.2.ctorData d.index p.original.numParams d.numFields q)

/-- A block published on top of an earlier context. -/
theorem ctorOK_block {xs : List Declaration} {Γ Γ' : Context} (b : Block)
    (old : CtorOK xs Γ) (owners : OwnersTyped Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (nodup : (b.entries.map (·.constant.index)).Nodup)
    (hC : ∀ k np nf q, Γ'.2.ctorData k np nf q ↔ Γ.2.ctorData k np nf q ∨
      ∃ m ∈ b.members, ∃ d ∈ m.ctors, d.index = k ∧ np = b.numParams ∧ nf = d.numFields) :
    (∀ k np nf q np' nf' q', Γ'.2.ctorData k np nf q → Γ'.2.ctorData k np' nf' q' →
      np = np' ∧ nf = nf') ∧
    (∀ m ∈ b.members, ∀ d ∈ m.ctors, ∀ q, Γ'.2.ctorData d.index b.numParams d.numFields q) ∧
    (∀ k np nf q, Γ.2.ctorData k np nf q → Γ'.2.ctorData k np nf q) := by
  have newFresh {m : Member} (hm : m ∈ b.members) {d : Constructor} (hd : d ∈ m.ctors) :
      Fresh Γ d.index := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    exact fresh _ (ctor_entry hi hj)
  refine ⟨?_, fun m hm d hd q => (hC _ _ _ _).mpr (.inr ⟨m, hm, d, hd, rfl, rfl, rfl⟩),
    fun k np nf q h => (hC _ _ _ _).mpr (.inl h)⟩
  intro k np nf q np' nf' q' h1 h2
  rcases (hC _ _ _ _).mp h1 with o1 | ⟨m, hm, d, hd, hk, hnp, hnf⟩ <;>
    rcases (hC _ _ _ _).mp h2 with o2 | ⟨m', hm', d', hd', hk', hnp', hnf'⟩
  · exact old.1 _ _ _ _ _ _ _ o1 o2
  · obtain ⟨u, t, q0, ty⟩ := owners.ctorData _ _ _ _ o1
    exact (newFresh hm' hd' u t q0 (hk' ▸ ty)).elim
  · obtain ⟨u, t, q0, ty⟩ := owners.ctorData _ _ _ _ o2
    exact (newFresh hm hd u t q0 (hk ▸ ty)).elim
  · have := block_ctor_unique nodup hm hm' hd hd' (hk.trans hk'.symm)
    subst this
    exact ⟨hnp.trans hnp'.symm, hnf.trans hnf'.symm⟩

/-- Constructor data persists and is functional along an admitted history. -/
theorem ctorOK_of_admits {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) : CtorOK xs Γ := by
  induction h with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · intro k np nf q np' nf' q' h; exact nomatch h
    · intro b hb; exact nomatch hb
    · intro p hp; exact nomatch hp
  | point prev names step ih =>
    cases step
    refine ⟨ih.1, fun b hb => ih.2.1 b (by simpa using hb), fun p hp => ih.2.2 p (by simpa using hp)⟩
  | @quotient prior before after d prev names step ih =>
    cases step
    rcases d with ⟨i, k, e, q, ctor⟩
    cases k <;> exact ⟨ih.1, fun b hb => ih.2.1 b (by simpa using hb),
      fun p hp => ih.2.2 p (by simpa using hp)⟩
  | @family prior before after b prev fresh names auth step ih =>
    have own := (owned prev).1
    have hres := familyResult step
    subst hres
    obtain ⟨hf, hb, hold⟩ := ctorOK_block (Γ' := published (Reserved.roles (canonical prior)) before b) b ih
      own fresh (family_entries_nodup step) (fun k np nf q => Iff.rfl)
    refine ⟨hf, ?_, ?_⟩
    · intro b' hb' m hm d hd q
      rcases List.mem_cons.mp hb' with he | hb'
      · cases he; exact hb m hm d hd q
      · exact hold _ _ _ _ (ih.2.1 b' hb' m hm d hd q)
    · intro p hp m hm d hd q
      rcases List.mem_cons.mp hp with he | hp
      · exact nomatch he
      · exact hold _ _ _ _ (ih.2.2 p hp m hm d hd q)
  | @nested prior after p c shadow layout aux prev sources names priv auth step ih =>
    have own := (owned prev).1
    have hres := step.publication
    subst hres
    obtain ⟨hf, hb, hold⟩ := ctorOK_block (Γ' := p.published (markPrivate c.before c.hidden)
      (Reserved.roles (canonical prior))) p.original ih own
      (fun e he => (step.fresh.2 _ (by simp only [List.mem_append]; exact .inl (.inl
        (List.mem_map_of_mem he)))).2)
      (nested_entries_nodup step) (fun k np nf q => Iff.rfl)
    refine ⟨hf, ?_, ?_⟩
    · intro b' hb' m hm d hd q
      rcases List.mem_cons.mp hb' with he | hb'
      · exact nomatch he
      · exact hold _ _ _ _ (ih.2.1 b' hb' m hm d hd q)
    · intro p' hp m hm d hd q
      rcases List.mem_cons.mp hp with he | hp
      · cases he; exact hb m hm d hd q
      · exact hold _ _ _ _ (ih.2.2 p' hp m hm d hd q)

/-! ## The table's records -/

theorem level_decl (A B : Names) (ps : List ConLeche.Name) :
    ∀ l : Level, level (declarationNames A ps) l = level (declarationNames B ps) l := by
  intro l
  induction l <;> simp_all [level, declarationNames]

open VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedSourceView
  VLean.FamilySoundness.NestedLiteralRename in
/-- Renaming the positional slot names of an encoded type gives the type at the history's names. -/
theorem rename_term_decl (r : ConLeche.Name → ConLeche.Name) (N : Names)
    (hr : ∀ i, r (indexNames.constant i) = N.constant i) (ps : List ConLeche.Name) :
    ∀ t : Expr, renameExpr r id (term (declarationNames indexNames ps) id t) =
      term (declarationNames N ps) id t
  | .bvar i => rfl
  | .fvar i t => by simp [term, renameExpr, rename_term_decl r N hr ps t]
  | .sort u => by simp [term, renameExpr, renameLevel_id, level_decl indexNames N ps]
  | .const c vs => by
    have hc : r ((declarationNames indexNames ps).constant c) = (declarationNames N ps).constant c := hr c
    simp [term, renameExpr, hc, List.map_map, Function.comp_def, renameLevel_id,
      level_decl indexNames N ps]
  | .app f a => by simp [term, renameExpr, rename_term_decl r N hr ps f, rename_term_decl r N hr ps a]
  | .lam a b => by simp [term, renameExpr, rename_term_decl r N hr ps a, rename_term_decl r N hr ps b]
  | .pi a b => by simp [term, renameExpr, rename_term_decl r N hr ps a, rename_term_decl r N hr ps b]
  | .letE t v b => by
    simp [term, renameExpr, rename_term_decl r N hr ps t, rename_term_decl r N hr ps v,
      rename_term_decl r N hr ps b]
  | .natLit n => rfl
  | .strLit s => rfl
  | .proj c i t => by
    have hc : r ((declarationNames indexNames ps).constant c) = (declarationNames N ps).constant c := hr c
    simp [term, renameExpr, hc, rename_term_decl r N hr ps t]

theorem formals_nodup (k : Nat) : (formals k).Nodup := by
  unfold formals
  exact List.Pairwise.map _ (fun a b hab h => hab (by simpa using h)) List.nodup_range

theorem formals_length (k : Nat) : (formals k).length = k := by simp [formals]

theorem record_value (e : SourceEntry) : e.record.toConstantVal = e.value := by
  cases e <;> rfl

theorem record_name (e : SourceEntry) : e.record.name = indexNames.constant e.index := by
  unfold ConLeche.ConstantInfo.name
  rw [record_value]; rfl

theorem entry_names_nodup {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) :
    (source.environment.consts.map ConLeche.ConstantInfo.name).Nodup := by
  have : source.environment.consts.map ConLeche.ConstantInfo.name =
      (source.entries.map SourceEntry.index).map indexNames.constant := by
    simp [Sources.environment, List.map_map, Function.comp_def, record_name]
  rw [this]
  exact List.Pairwise.map _ (fun a b hab h => hab (by simpa [indexNames] using h)) source.distinct

theorem env_find_entry {before : Context} {groups : List SourceGroup} (source : Sources before groups)
    {k : ConLeche.Name} {ci : ConLeche.ConstantInfo} (h : source.environment.find? k = some ci) :
    ∃ e ∈ source.entries, ci = e.record ∧ k = indexNames.constant e.index := by
  have hm := find_mem h
  have hn := find_name h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, rfl, by rw [← hn, record_name]⟩

theorem entry_find {before : Context} {groups : List SourceGroup} (source : Sources before groups)
    {e : SourceEntry} (he : e ∈ source.entries) :
    source.environment.find? (indexNames.constant e.index) = some e.record := by
  have := find_of_nodup _ (entry_names_nodup source) e.record (List.mem_map_of_mem he)
  rw [record_name] at this
  exact this

/-! ## The three readings -/

/-- **The table is a source view**: every record is a published raw slot with its arity and
template, stored at the positional name with the positional formals. -/
theorem sources_sourceView {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) :
    VLean.FamilySoundness.NestedSourceView.SourceView before.1 indexNames source.environment := by
  intro key ci hfind
  obtain ⟨e, he, rfl, rfl⟩ := env_find_entry source hfind
  obtain ⟨⟨q, hq⟩, ⟨hlbr, hfvb, hlpb⟩, -⟩ := source.valid e he
  refine ⟨e.index, e.arity, q, e.type, rfl, hq, ?_, ?_, ?_, hlpb, hfvb⟩
  · rw [record_value]; exact formals_nodup _
  · rw [record_value]; exact formals_length _
  · rw [record_value]; rfl

/-- **Every family record's constructors are table records.** -/
theorem sources_constructorsResolve {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) : ConstructorsResolve source.environment.find? := by
  intro n cv caps hfind k hk
  obtain ⟨e, he, hrec, rfl⟩ := env_find_entry source hfind
  cases e with
  | typeOnly i a t => simp [SourceEntry.record] at hrec
  | alias i t u => simp [SourceEntry.record] at hrec
  | definition i arity type body => simp [SourceEntry.record] at hrec
  | ctor g m c j nf => simp [SourceEntry.record] at hrec
  | former g m =>
    simp only [SourceEntry.record, ConLeche.ConstantInfo.indInfo.injEq] at hrec
    obtain ⟨-, rfl⟩ := hrec
    simp only [List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨nf, hmem⟩ := source.complete _ he g m rfl j c hj
    exact ⟨_, _, _, _, by simpa [SourceEntry.record, SourceEntry.index] using entry_find source hmem⟩


/-! ## The stored records of a source group -/

/-- A group of the history, as the stored environment holds it: the family records and the
constructor records of its slots, at the history's names, with the fixed formals and the stored
types of the group's raw data, and the constructors' field counts as the public context carries
them. -/
structure GroupStored (n : Names) (E : ConLeche.Env) (before : Context) (g : SourceGroup) : Prop where
  former : ∀ m ∈ g.members, ∃ cv caps,
    E.find? (n.constant m.former.index) = some (.indInfo cv caps) ∧
    cv.levelParams = formals g.numUniverses ∧
    cv.type = term (declarationNames n cv.levelParams) id m.former.type ∧
    caps.all = g.members.map (fun x => n.constant x.former.index) ∧
    caps.nparams = g.numParams ∧ caps.ctors = m.ctors.map (fun x => n.constant x.index)
  ctor : ∀ m ∈ g.members, ∀ c ∈ m.ctors, ∃ cv nf,
    E.find? (n.constant c.index) =
      some (.ctorInfo cv g.numParams nf (n.constant m.former.index)) ∧
    cv.levelParams = formals g.numUniverses ∧
    cv.type = term (declarationNames n cv.levelParams) id c.type ∧
    ∀ q, before.2.ctorData c.index g.numParams nf q

theorem formals_eq (k : Nat) : familyFormals k = formals k := rfl

theorem groupStored_of_family {n : Names} {E : ConLeche.Env} {before : Context} {b : Block}
    (hs : StoresFamily n E b)
    (hctor : ∀ m ∈ b.members, ∀ d ∈ m.ctors, ∀ q,
      before.2.ctorData d.index b.numParams d.numFields q) :
    GroupStored n E before (SourceGroup.ofBlock b) := by
  constructor
  · intro m hm
    simp only [SourceGroup.ofBlock, List.mem_map] at hm
    obtain ⟨mb, hmb, rfl⟩ := hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmb
    obtain ⟨ci, hfind, -, -, hty, hfm, hrest⟩ := hs _ (former_entry hi)
    cases ci <;> simp only at hrest <;> try contradiction
    rename_i cv caps
    obtain ⟨m', hm', hall, hnp, -, -, hctors⟩ := hrest
    rw [hi] at hm'
    obtain rfl := Option.some.inj hm'
    refine ⟨cv, caps, hfind, hfm, hty, ?_, hnp, ?_⟩
    · simp only [SourceGroup.ofBlock, List.map_map, Function.comp_def] at hall ⊢; exact hall
    · simp only [List.map_map]
      rw [hctors]
      rfl
  · intro m hm c hc
    simp only [SourceGroup.ofBlock, List.mem_map] at hm
    obtain ⟨mb, hmb, rfl⟩ := hm
    simp only [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmb
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨ci, hfind, -, -, hty, hfm, hrest⟩ := hs _ (ctor_entry hi hj)
    cases ci <;> simp only at hrest <;> try contradiction
    rename_i cv np nf parent
    obtain ⟨m', c', hm', hc', hnp, hnf, hpar⟩ := hrest
    rw [hi] at hm'
    obtain rfl := Option.some.inj hm'
    rw [hj] at hc'
    obtain rfl := Option.some.inj hc'
    subst hnp hnf hpar
    exact ⟨cv, _, hfind, hfm, hty, hctor mb hmb d hd⟩

theorem groupStored_of_nested {n : Names} {E : ConLeche.Env} {before : Context} {p : PublicBlock}
    (hs : StoredNested n E p)
    (hctor : ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ q,
      before.2.ctorData d.index p.original.numParams d.numFields q) :
    GroupStored n E before (SourceGroup.ofBlock p.original) := by
  constructor
  · intro m hm
    simp only [SourceGroup.ofBlock, List.mem_map] at hm
    obtain ⟨mb, hmb, rfl⟩ := hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmb
    obtain ⟨cv, caps, hfind, -, -, hty, hfm, hall, hnp, hctors⟩ := hs.formers i mb hi
    refine ⟨cv, caps, hfind, hfm, hty, ?_, hnp, ?_⟩
    · simp only [SourceGroup.ofBlock, List.map_map, Function.comp_def] at hall ⊢; exact hall
    · simp only [List.map_map]
      rw [hctors]
      rfl
  · intro m hm c hc
    simp only [SourceGroup.ofBlock, List.mem_map] at hm
    obtain ⟨mb, hmb, rfl⟩ := hm
    simp only [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmb
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨cv, np, nf, parent, hfind, -, -, hty, hfm, hnp, hnf, hpar⟩ := hs.constructors i j mb d hi hj
    subst hnp hnf hpar
    exact ⟨cv, _, hfind, hfm, hty, hctor mb hmb d hd⟩

/-- **Every group of the history is stored**, with the public constructor data it published. -/
theorem groupStored_of_history {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {before : Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (hist : Admits prior before) (s : HistoryModel V prior before n a base) (ready : s.NestedReady)
    {g : SourceGroup} (hg : g ∈ sourceGroups prior) : GroupStored n s.env before g := by
  have ok := ctorOK_of_admits hist
  simp only [sourceGroups, List.mem_filterMap] at hg
  obtain ⟨d, hd, hgd⟩ := hg
  cases d with
  | point _ => simp at hgd
  | quotient _ => simp at hgd
  | family b =>
    simp only [Option.some.injEq] at hgd
    subst hgd
    exact groupStored_of_family (s.interprets.2.2.1 b hd) (ok.2.1 b hd)
  | nested p =>
    simp only [Option.some.injEq] at hgd
    subst hgd
    exact groupStored_of_nested (ready p hd).1 (ok.2.2 p hd)

/-! ## Family lookups -/

theorem cv_rename_eq {r : ConLeche.Name → ConLeche.Name} {N : Names}
    (hr : ∀ i, r (indexNames.constant i) = N.constant i) {i k : Nat} {t : Expr}
    {cv'' : ConLeche.ConstantVal} (hname : cv''.name = N.constant i)
    (hlps : cv''.levelParams = formals k)
    (hty : cv''.type = term (declarationNames N cv''.levelParams) id t) :
    cv'' = VLean.TermAdmission.PublicRename.renameConstantVal r id
      ⟨indexNames.constant i, formals k, encode (formals k) t⟩ := by
  cases cv'' with
  | mk nm lps ty =>
    simp only at hname hlps hty
    simp only [VLean.TermAdmission.PublicRename.renameConstantVal, List.map_id, ConLeche.ConstantVal.mk.injEq]
    refine ⟨by rw [hname, hr], hlps, ?_⟩
    rw [hty, hlps]
    unfold encode
    exact (rename_term_decl r N hr _ t).symm

/-- **The table's family and constructor records are the stored ones**, at the history's names
(`r` sends each positional slot name to the history's), on the fields the walk consumes. -/
theorem sources_familyLookups {before : Context} {groups : List SourceGroup}
    (source : Sources before groups) {n : Names} {E : ConLeche.Env}
    (stored : ∀ g ∈ groups, GroupStored n E before g)
    (functional : ∀ k np nf q np' nf' q', before.2.ctorData k np nf q →
      before.2.ctorData k np' nf' q' → np = np' ∧ nf = nf')
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ i, r (indexNames.constant i) = n.constant i) :
    FamilyLookups r source.environment.find? E.find? := by
  constructor
  · intro n0 cv caps hfind
    obtain ⟨e, he, hrec, rfl⟩ := env_find_entry source hfind
    obtain ⟨-, -, hvalid⟩ := source.valid e he
    cases e with
    | typeOnly i a t => simp [SourceEntry.record] at hrec
    | alias i t u => simp [SourceEntry.record] at hrec
    | definition i arity type body => simp [SourceEntry.record] at hrec
    | ctor g m c j nf => simp [SourceEntry.record] at hrec
    | former g m =>
      simp only [SourceEntry.record, ConLeche.ConstantInfo.indInfo.injEq] at hrec
      obtain ⟨rfl, rfl⟩ := hrec
      obtain ⟨hg, hm, -⟩ := hvalid
      obtain ⟨cv'', caps'', hfind'', hlps, hty, hall, hnp, hctors⟩ := (stored g hg).former m hm
      have hname : cv''.name = n.constant m.former.index := by
        exact find_name hfind''
      have hcv := cv_rename_eq hr hname hlps hty
      refine ⟨caps'', ?_, ?_, ?_, ?_⟩
      · simp only [SourceEntry.index, SourceEntry.value, SourceEntry.arity, SourceEntry.type]
        rw [hr, ← hcv]
        exact hfind''
      · rw [hall]; simp [List.map_map, Function.comp_def, hr]
      · rw [hctors]; simp [List.map_map, Function.comp_def, hr]
      · exact hnp
  · intro n0 cv np nf parent hfind
    obtain ⟨e, he, hrec, rfl⟩ := env_find_entry source hfind
    obtain ⟨-, -, hvalid⟩ := source.valid e he
    cases e with
    | typeOnly i a t => simp [SourceEntry.record] at hrec
    | alias i t u => simp [SourceEntry.record] at hrec
    | definition i arity type body => simp [SourceEntry.record] at hrec
    | former g m => simp [SourceEntry.record] at hrec
    | ctor g m c j nf0 =>
      simp only [SourceEntry.record, ConLeche.ConstantInfo.ctorInfo.injEq] at hrec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrec
      obtain ⟨hg, hm, hj, -, q, hq⟩ := hvalid
      obtain ⟨cv'', nf'', hfind'', hlps, hty, hdata⟩ :=
        (stored g hg).ctor m hm c (List.mem_of_getElem? hj)
      obtain ⟨-, hnf⟩ := functional _ _ _ _ _ _ _ hq (hdata q)
      subst hnf
      have hname : cv''.name = n.constant c.index := by
        exact find_name hfind''
      have hcv := cv_rename_eq hr hname hlps hty
      simp only [SourceEntry.index, SourceEntry.value, SourceEntry.arity, SourceEntry.type]
      rw [hr, hr, ← hcv]
      exact hfind''

/-- **The same, from the history**: the groups of the table are groups of the earlier history. -/
theorem sources_familyLookups_of_history {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
    {before : Context} {groups : List SourceGroup} {n : Names} {a : Nat → List Nat → V}
    {base : ConLeche.Env} (hist : Admits prior before) (s : HistoryModel V prior before n a base)
    (ready : s.NestedReady) (source : Sources before groups)
    (hgroups : ∀ g ∈ groups, g ∈ sourceGroups prior)
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ i, r (indexNames.constant i) = n.constant i) :
    FamilyLookups r source.environment.find? s.env.find? :=
  sources_familyLookups source (fun g hg => groupStored_of_history hist s ready (hgroups g hg))
    (ctorOK_of_admits hist).1 r hr

end VLean.FamilySoundness.NestedSourcesBridge





