import Proof.EndToEnd.Encoder
import Batteries.Tactic.OpenPrivate

/-! A successful context index stores the submitted declarations in order
and maps each declared name to the position of its unique owner. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private Entry Entry.decl Entry.deps Entry.mk Owners declNames declDeps indexContext
  from Proof.EndToEnd.Encoder

/-- A loop in `Option` whose body never breaks maintains an invariant on the
consumed prefix. -/
private theorem forIn_invariant {α β : Type} {f : α → β → Option (ForInStep β)}
    (inv : List α → β → Prop) :
    ∀ (xs pre : List α) (init out : β), inv pre init →
      (∀ a ∈ xs, ∀ (pre : List α) (b : β) (r : ForInStep β), inv pre b → f a b = some r →
        ∃ b', r = .yield b' ∧ inv (pre ++ [a]) b') →
      forIn xs init f = some out → inv (pre ++ xs) out
  | [], pre, init, out, start, _, h => by
    rw [List.forIn_nil] at h
    obtain rfl : init = out := Option.some.inj h
    simpa using start
  | a :: xs, pre, init, out, start, step, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', rfl, next⟩ := step a (List.mem_cons_self ..) pre init r start first
    have done := forIn_invariant inv xs (pre ++ [a]) b' out next
      (fun a' ha' => step a' (List.mem_cons_of_mem _ ha')) rest
    simpa using done

/-- The owner map after the names `names` of the declaration at position
`size` were added to `before`. -/
private structure Named (target : Name) (size : Nat) (before : Owners) (names : List Name)
    (after : Owners) : Prop where
  lookup : ∀ n id, after[n]? = some id ↔ before[n]? = some id ∨ (n ∈ names ∧ id = size)
  fresh : ∀ n ∈ names, n ≠ .anonymous ∧ n ≠ target ∧ n ≠ sorryAxName
  nodup : names.Nodup

/-- The index of the declarations `context`. Entries follow the submitted
order. A name resolves to a position exactly when the declaration there
declares it, so no name has two owners. -/
structure Indexed (target : Name) (context : List Declaration) (owners : Owners)
    (entries : Array Entry) : Prop where
  entries : entries.toList = context.map fun d => Entry.mk d (declDeps d)
  lookup : ∀ n id, owners[n]? = some id ↔ ∃ d, context[id]? = some d ∧ n ∈ declNames d
  fresh : ∀ d ∈ context, ∀ n ∈ declNames d, n ≠ .anonymous ∧ n ≠ target ∧ n ≠ sorryAxName
  nodup : ∀ d ∈ context, (declNames d).Nodup

private theorem named_step {target : Name} {size : Nat} {before after : Owners}
    {names : List Name} {name : Name} {r : ForInStep Owners}
    (inv : Named target size before names after)
    (h : (do
      guard (name != Name.anonymous && name != target && name != sorryAxName &&
        !after.contains name)
      pure (ForInStep.yield (after.insert name size)) : Option (ForInStep Owners)) = some r) :
    ∃ b', r = .yield b' ∧ Named target size before (names ++ [name]) b' := by
  obtain ⟨_, guarded, out⟩ := Option.bind_eq_some_iff.mp h
  have ok := (Option.guard_eq_some' _).mp guarded
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨notAnonymous, notTarget⟩, notSorry⟩, absent⟩ := ok
  have unowned : after[name]? = none := Std.HashMap.getElem?_eq_none_of_contains_eq_false absent
  have notListed : name ∉ names := fun mem => by
    have := (inv.lookup name size).mpr (Or.inr ⟨mem, rfl⟩)
    rw [unowned] at this
    cases this
  refine ⟨_, (Option.some.inj out).symm, ?_, ?_, ?_⟩
  · intro n id
    rw [Std.HashMap.getElem?_insert]
    by_cases same : name = n
    · subst same
      rw [ite_eq_left (by simp)]
      constructor
      · intro hit
        exact Or.inr ⟨by simp, (Option.some.inj hit).symm⟩
      · rintro (old | ⟨_, rfl⟩)
        · have := (inv.lookup name id).mpr (Or.inl old)
          rw [unowned] at this
          cases this
        · rfl
    · have other : n ≠ name := fun h => same h.symm
      have listed : n ∈ names ++ [name] ↔ n ∈ names := by simp [other]
      rw [ite_eq_right (by simpa using same), inv.lookup n id, listed]
  · intro n mem
    rcases List.mem_append.mp mem with old | new
    · exact inv.fresh n old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨notAnonymous, notTarget, notSorry⟩
  · refine List.nodup_append.mpr ⟨inv.nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun same => notListed (same ▸ ha)

private theorem named_start (target : Name) (size : Nat) (before : Owners) :
    Named target size before [] before :=
  ⟨by simp, by simp, List.nodup_nil⟩

private theorem indexed_step {target : Name} {context : List Declaration} {decl : Declaration}
    {s : Owners × Array Entry} {after : Owners}
    (inv : Indexed target context s.1 s.2)
    (named : Named target s.2.size s.1 (declNames decl) after) :
    Indexed target (context ++ [decl]) after (s.2.push (Entry.mk decl (declDeps decl))) := by
  have size : s.2.size = context.length := by
    rw [Array.size_eq_length_toList, inv.entries, List.length_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Array.toList_push, inv.entries, List.map_append, List.map_singleton]
  · intro n id
    rw [named.lookup, inv.lookup, size]
    constructor
    · rintro (⟨d, hit, owns⟩ | ⟨owns, rfl⟩)
      · exact ⟨d, by
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
          exact hit, owns⟩
      · exact ⟨decl, List.getElem?_concat_length, owns⟩
    · rintro ⟨d, hit, owns⟩
      rw [List.getElem?_append] at hit
      split at hit
      · exact Or.inl ⟨d, hit, owns⟩
      · rename_i past
        have last : id - context.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hit).1
          simpa using this
        rw [last] at hit
        obtain rfl : decl = d := Option.some.inj hit
        exact Or.inr ⟨owns, by omega⟩
  · intro d mem
    rcases List.mem_append.mp mem with old | new
    · exact inv.fresh d old
    · obtain rfl := List.mem_singleton.mp new
      exact named.fresh
  · intro d mem
    rcases List.mem_append.mp mem with old | new
    · exact inv.nodup d old
    · obtain rfl := List.mem_singleton.mp new
      exact named.nodup

/-- Invert a successful index. -/
theorem indexContext_indexed {context : List Declaration} {target : Name} {owners : Owners}
    {entries : Array Entry} (h : indexContext context target = some (owners, entries)) :
    Indexed target context owners entries := by
  unfold indexContext at h
  obtain ⟨s, loop, out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj out)
  have start : Indexed target [] (∅ : Owners) (#[] : Array Entry) :=
    ⟨rfl, by simp, by simp, by simp⟩
  have done := forIn_invariant (fun pre (s : Owners × Array Entry) => Indexed target pre s.1 s.2)
    context [] (∅, #[]) s start ?_ loop
  · simpa using done
  · intro decl _ pre b r inv body
    obtain ⟨after, inner, out⟩ := Option.bind_eq_some_iff.mp body
    have named := forIn_invariant (Named target b.2.size b.1) (declNames decl) [] b.1 after
      (named_start target b.2.size b.1) (fun name _ pre o r inv h => named_step inv h) inner
    exact ⟨_, (Option.some.inj out).symm, indexed_step inv (by simpa using named)⟩

namespace Indexed

variable {target : Name} {context : List Declaration} {owners : Owners} {entries : Array Entry}

theorem size (indexed : Indexed target context owners entries) :
    entries.size = context.length := by
  rw [Array.size_eq_length_toList, indexed.entries, List.length_map]

theorem entry (indexed : Indexed target context owners entries) (id : Nat) :
    entries[id]? = context[id]?.map fun d => Entry.mk d (declDeps d) := by
  rw [← Array.getElem?_toList, indexed.entries, List.getElem?_map]

/-- An entry is the declaration at its position with that declaration's dependencies. -/
theorem entry_eq (indexed : Indexed target context owners entries) {id : Nat} {e : Entry}
    (hit : entries[id]? = some e) :
    ∃ d, context[id]? = some d ∧ e = Entry.mk d (declDeps d) := by
  rw [indexed.entry id] at hit
  obtain ⟨d, at_, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨d, at_, rfl⟩

/-- A declared name has one owner position. -/
theorem owner_unique (indexed : Indexed target context owners entries) {n : Name} {i j : Nat}
    {d d' : Declaration} (hi : context[i]? = some d) (hj : context[j]? = some d')
    (ni : n ∈ declNames d) (nj : n ∈ declNames d') : i = j :=
  Option.some.inj (((indexed.lookup n i).mpr ⟨d, hi, ni⟩).symm.trans
    ((indexed.lookup n j).mpr ⟨d', hj, nj⟩))

/-- The declared names of the whole context are pairwise distinct. -/
theorem names_nodup (indexed : Indexed target context owners entries) :
    (context.flatMap declNames).Nodup := by
  refine List.nodup_flatMap.mpr ⟨indexed.nodup, List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj lt n ni nj
  have same := indexed.owner_unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
    ni nj
  omega

end Indexed

end VLean.EndToEnd.Encoder
