import Proof.K.Nested.Formation.Sources.Entries

/-! One source list for an admitted history. It has one entry at every typed
index, of a kind that records more than the type whenever a valid entry of
such a kind exists. The list depends on the history alone. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Sources
open Core Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck TermAdmission

variable {ds : List Declaration} {before : Context}

/-- The list has an entry at every typed index and the record of every valid
entry that is not type-only. The valid formers and constructors are entries
themselves. -/
structure Covers {before : Context} {groups : List SourceGroup} (src : Sources before groups) : Prop where
  typed : ∀ {i}, HasType before i → ∃ e ∈ src.entries, e.index = i
  typeUnique : ∀ e ∈ src.entries, ∀ {u t q}, before.1.constType e.index u t q → e.arity = u ∧ e.type = t
  record : ∀ {e : SourceEntry}, e.valid before groups → Informative e → e.record ∈ src.environment.consts
  family : ∀ {e : SourceEntry}, e.valid before groups → InFamily e → e ∈ src.entries

/-- The selected entry at an index: valid, and type-only as a last resort. -/
private def Best (before : Context) (groups : List SourceGroup) (i : Nat) (e : SourceEntry) : Prop :=
  e.valid before groups ∧ e.index = i ∧
    ∀ e' : SourceEntry, e'.valid before groups → e'.index = i → Informative e' → Informative e

private theorem best_exists (h : Admits ds before) {i : Nat} (typed : HasType before i) :
    ∃ e, Best before (sourceGroups ds) i e := by
  by_cases some_ : ∃ e : SourceEntry, e.valid before (sourceGroups ds) ∧ e.index = i ∧ Informative e
  · obtain ⟨e, valid, index, kind⟩ := some_
    exact ⟨e, valid, index, fun _ _ _ _ => kind⟩
  · obtain ⟨u, t, q, type⟩ := typed
    exact ⟨.typeOnly i u t, ⟨⟨q, type⟩, type_syntax h type, trivial⟩, rfl,
      fun e valid index kind => (some_ ⟨e, valid, index, kind⟩).elim⟩

/-- Every admitted history has a source list which covers all its entries. -/
theorem sources_of_admits (h : Admits ds before) :
    ∃ src : Sources before (sourceGroups ds), Covers src := by
  classical
  let pick (i : Nat) : SourceEntry :=
    if typed : HasType before i then Classical.choose (best_exists h typed) else .typeOnly i 0 (.sort .zero)
  have picked {i : Nat} (typed : HasType before i) : Best before (sourceGroups ds) i (pick i) := by
    simp only [pick, dite_eq_left typed]
    exact Classical.choose_spec (best_exists h typed)
  let indices := (historyEntries ds).map Prod.fst
  have present {i : Nat} : i ∈ indices ↔ HasType before i := by
    rw [typeInHistory h i]
    simp [indices]
  let entries := indices.map pick
  have entry {e : SourceEntry} (mem : e ∈ entries) : Best before (sourceGroups ds) e.index e := by
    obtain ⟨i, at_, rfl⟩ := List.mem_map.mp mem
    have best := picked (present.mp at_)
    rw [best.2.1]
    exact best
  have here {i : Nat} (typed : HasType before i) : pick i ∈ entries :=
    List.mem_map_of_mem (present.mpr typed)
  have typedAt {e : SourceEntry} (valid : e.valid before (sourceGroups ds)) : HasType before e.index :=
    let ⟨q, type⟩ := valid_typed valid
    ⟨_, _, q, type⟩
  have family {e : SourceEntry} (valid : e.valid before (sourceGroups ds)) (kind : InFamily e) :
      e ∈ entries := by
    have best := picked (typedAt valid)
    have same := family_only h valid best.1 kind (best.2.2 e valid rfl kind.informative) best.2.1.symm
    exact same ▸ here (typedAt valid)
  let src : Sources before (sourceGroups ds) :=
    { entries
      distinct := by
        have same : entries.map SourceEntry.index = indices := by
          rw [List.map_map]
          exact (List.map_congr_left fun i at_ => (picked (present.mp at_)).2.1).trans (List.map_id _)
        rw [same]
        exact indicesDistinct h
      valid := fun e mem => (entry mem).1
      complete := by
        rintro e mem g m rfl j c position
        have valid := (entry mem).1
        obtain ⟨nf, ctor⟩ := ctor_valid h valid.2.2.1 valid.2.2.2.1 position
        exact ⟨nf, family ctor trivial⟩ }
  refine ⟨src, ?_, ?_, ?_, family⟩
  · intro i typed
    exact ⟨pick i, here typed, (picked typed).2.1⟩
  · intro e mem u t q type
    obtain ⟨_, own⟩ := valid_typed (src.valid e mem)
    exact type_unique h own type
  · intro e valid kind
    have best := picked (typedAt valid)
    rw [record_unique h valid best.1 kind (best.2.2 e valid rfl kind) best.2.1.symm]
    exact List.mem_map_of_mem (here (typedAt valid))

/-- A covering list holds every member of the earlier groups. -/
theorem Covers.former {src : Sources before (sourceGroups ds)} (cover : Covers src) (h : Admits ds before)
    {g : SourceGroup} {m : SourceMember} (group : g ∈ sourceGroups ds) (member : m ∈ g.members) :
    SourceEntry.former g m ∈ src.entries :=
  cover.family (former_valid h group member) trivial

end VLean.K.Nested.Formation.Sources
