import Proof.Families.NestedStagedInert
import Proof.Families.NestedPublicRowsRename
import Proof.Families.NestedLiteralWalkRename

/-!
# The source table's formers avoid `Quot` and `Nat.zero` after the internal renaming

Every inductive record of the source table is a former of an earlier family block or of an earlier
nested block's original. At the internal naming such a former is named by an authenticated reserved
family (`Eq`, `Nat`, `Bool`, `List`, `Char`, `String`), by a numeral, or, for a nested block, by a
name with a positive numeric root. None of these is `Quot` or `Nat.zero`, so a renaming that sends
the positional name of each slot to its internal name never maps a source family to either.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedSourceAvoid
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission
open VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedFormerNames
  VLean.FamilySoundness.NestedSourcesBridge
open VLean.FamilySoundness.NestedLiteralWalkRename (QuotAvoid)
open VLean.FamilySoundness.NestedPublicRowsRename (NatAvoid)

/-- The shapes the internal name of an earlier former can take. -/
def FormerHead (name : ConLeche.Name) : Prop :=
  (∃ id, Reserved.familyRecord name = some id) ∨ (∃ id, Reserved.generatedFamilies.lookup name = some id) ∨
    (∃ j, name = .num .anonymous j) ∨ rootNumber name ≠ 0

theorem formerHead_cases {xs : List Declaration} {Γ₀ : Context} (h : Admits xs Γ₀) {b : Block}
    (o : Origin xs b) {m : Member} (hm : m ∈ b.members) (base : ConLeche.Env) :
    FormerHead ((historyNames xs (base.consts.map (·.name))).constant m.former.index) := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  have entry := former_entry hj
  rcases o with fam | ⟨p, nest, rfl⟩
  · have present : (m.former.index, m.former.name) ∈ (Declaration.family b).constants :=
      List.mem_map_of_mem (f := fun e : Entry => (e.constant.index, e.constant.name)) entry
    obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp fam
    have suf : Declaration.family b :: t <:+ xs := ⟨s, eq.symm⟩
    rcases historyNameCases h suf present (fun p => by intro e; cases e) base with
      ⟨name, hit, -, eqn⟩ | ⟨k, eqn, -⟩
    · rw [eqn]
      have nd := constants_nodup h fam
      have look := lookupOfMem nd present
      simp only [canonical, look] at hit
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hit
      obtain ⟨matched, rfl⟩ := hit
      rcases blockMatches_former matched hm with ⟨id, hid⟩ | ⟨id, hid⟩
      · exact Or.inl ⟨id, hid⟩
      · exact Or.inr (Or.inl ⟨id, hid⟩)
    · rw [eqn]; exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · have present : (m.former.index, m.former.name) ∈ (Declaration.nested p).constants := by
      have e : (⟨m.former, .former j, p.original.numUniverses⟩ : Entry) ∈ p.original.entries := entry
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem e))
    rw [historyNamesNested h nest present]
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [rootNumber_scoped]
    simp [nestedNameRoot]

theorem FormerHead.ne {name target : ConLeche.Name} (hd : FormerHead name)
    (family : ∀ id, Reserved.familyRecord target ≠ some id)
    (generated : ∀ id, Reserved.generatedFamilies.lookup target ≠ some id)
    (notNum : ∀ j, target ≠ .num .anonymous j) (zero : rootNumber target = 0) : name ≠ target := by
  rintro rfl
  rcases hd with ⟨id, hid⟩ | ⟨id, hid⟩ | ⟨j, hj⟩ | root
  · exact family id hid
  · exact generated id hid
  · exact notNum j hj
  · exact root zero

theorem formerHead_ne_quot {name : ConLeche.Name} (hd : FormerHead name) : name ≠ ConLeche.quotName :=
  hd.ne (fun id => by
    unfold Reserved.familyRecord
    simp [ConLeche.eqName, ConLeche.natName, ConLeche.boolName, ConLeche.listName, ConLeche.charName,
      ConLeche.stringName, ConLeche.quotName])
    (fun id h => by
      have := VLean.FamilySoundness.NestedGeneratedRecords.generatedFamilies_quot
      rw [h] at this; cases this)
    (fun j => by simp [ConLeche.quotName]) (by decide)

theorem formerHead_ne_natZero {name : ConLeche.Name} (hd : FormerHead name) :
    name ≠ ConLeche.natZeroName :=
  hd.ne (fun id => by
    unfold Reserved.familyRecord
    simp [ConLeche.eqName, ConLeche.natName, ConLeche.boolName, ConLeche.listName, ConLeche.charName,
      ConLeche.stringName, ConLeche.natZeroName])
    (fun id h => by
      have := VLean.FamilySoundness.NestedGeneratedRecords.generatedFamilies_natZero
      rw [h] at this; cases this)
    (fun j => by simp [ConLeche.natZeroName]) (by decide)

theorem origin_suffix {xs prior : List Declaration} (suffix : prior <:+ xs) {b : Block}
    (o : Origin prior b) : Origin xs b := by
  rcases o with fam | ⟨p, mem, eq⟩
  · exact .inl (suffix.subset fam)
  · exact .inr ⟨p, suffix.subset mem, eq⟩

/-! ## The source table's families -/

/-- **Every inductive record of the source table is a former of an earlier block.** -/
theorem source_former_origin {before : Context} {groups : List SourceGroup} {prior : List Declaration}
    (src : PublicCheck.Sources before groups) (hg : groups = sourceGroups prior)
    {C : ConLeche.Name} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : src.environment.find? C = some (.indInfo cv caps)) :
    ∃ b, Origin prior b ∧ ∃ m ∈ b.members, C = PublicCheck.indexNames.constant m.former.index := by
  obtain ⟨e, he, hrec, rfl⟩ := env_find_entry src h
  have valid := (src.valid e he).2.2
  cases e with
  | typeOnly i a t => simp [PublicCheck.SourceEntry.record] at hrec
  | alias i t u => simp [PublicCheck.SourceEntry.record] at hrec
  | definition i arity type body => simp [PublicCheck.SourceEntry.record] at hrec
  | ctor g m c j nf => simp [PublicCheck.SourceEntry.record] at hrec
  | former g m =>
    obtain ⟨hgm, hmm, -⟩ := valid
    rw [hg] at hgm
    obtain ⟨d, hd, hdg⟩ := List.mem_filterMap.mp hgm
    cases d with
    | point _ => simp at hdg
    | quotient _ => simp at hdg
    | family b =>
      have hgb : g = SourceGroup.ofBlock b := (Option.some.inj hdg).symm
      subst hgb
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hmm
      exact ⟨b, .inl hd, m', hm', rfl⟩
    | nested p =>
      have hgb : g = SourceGroup.ofBlock p.original := (Option.some.inj hdg).symm
      subst hgb
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hmm
      exact ⟨p.original, .inr ⟨p, hd, rfl⟩, m', hm', rfl⟩

section Avoid
variable {xs prior : List Declaration} {Γ₀ : Context} {before : Context} {groups : List SourceGroup}
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (src : PublicCheck.Sources before groups)
  (hg : groups = sourceGroups prior) (base : ConLeche.Env) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (PublicCheck.indexNames.constant i) =
    (historyNames xs (base.consts.map (·.name))).constant i)

include full suffix src hg hr in
/-- **A source family's internal name is a former head**, never `Quot` or `Nat.zero`. -/
theorem source_head {C : ConLeche.Name} {cv : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (h : src.environment.find? C = some (.indInfo cv caps)) : FormerHead (r C) := by
  obtain ⟨b, o, m, hm, rfl⟩ := source_former_origin src hg h
  rw [hr]
  exact formerHead_cases full (origin_suffix suffix o) hm base

include full suffix src hg hr in
/-- **The renaming keeps `Quot` for no source family.** -/
theorem sources_quotAvoid : QuotAvoid r src.environment.find? := fun C cv caps h _ =>
  formerHead_ne_quot (source_head full suffix src hg base r hr h)

include full suffix src hg hr in
/-- **The renaming keeps `Nat.zero` for no source family.** -/
theorem sources_natAvoid : NatAvoid r src.environment := fun C cv caps h _ =>
  formerHead_ne_natZero (source_head full suffix src hg base r hr h)

end Avoid

end VLean.FamilySoundness.NestedSourceAvoid
