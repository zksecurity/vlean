import Proof.EndToEnd.Encoder
import Batteries.Tactic.OpenPrivate

/-! The resolver's depth-first traversal schedules each reached entry once,
after the owners of all its dependencies. The lemmas here hold for any owner
map and entry table. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

open private Entry Entry.decl Entry.deps Owners Visit Visit.seen Visit.order Visit.mk visit
  from Proof.EndToEnd.Encoder

/-- The declaration stored at an entry index. -/
def declAt (entries : Array Entry) (id : Nat) : Declaration :=
  (entries[id]?.map Entry.decl).getD default

theorem declAt_eq {entries : Array Entry} {id : Nat} {e : Entry} (hit : entries[id]? = some e) :
    declAt entries id = Entry.decl e := by
  simp [declAt, hit]

/-- A traversal state has scheduled exactly the entries `ids`, newest first. -/
structure Tracks (entries : Array Entry) (ids : List Nat) (v : Visit) : Prop where
  seen : ∀ id, (Visit.seen v).contains id = true ↔ id ∈ ids
  size : (Visit.seen v).size = ids.length
  nodup : ids.Nodup
  bound : ∀ id ∈ ids, id < entries.size
  order : Visit.order v = ids.map (declAt entries)

/-- Each listed entry depends only on names owned by entries listed after it. -/
def Scheduled (owners : Owners) (entries : Array Entry) : List Nat → Prop
  | [] => True
  | id :: rest =>
    (∀ e, entries[id]? = some e → ∀ n ∈ Entry.deps e, ∃ id' ∈ rest, owners[n]? = some id') ∧
      Scheduled owners entries rest

theorem Scheduled.owned {owners : Owners} {entries : Array Entry} :
    ∀ {pre : List Nat} {id : Nat} {post : List Nat},
      Scheduled owners entries (pre ++ id :: post) → ∀ {e : Entry}, entries[id]? = some e →
      ∀ n ∈ Entry.deps e, ∃ id' ∈ post, owners[n]? = some id'
  | [], _, _, h, _, hit, n, dep => h.1 _ hit n dep
  | _ :: pre, _, _, h, _, hit, n, dep => Scheduled.owned (pre := pre) h.2 hit n dep

/-- A traversal step from a state tracking `ids` adds the entries `new`. None
of them is on the active path and each satisfies `R`. -/
structure Grows (owners : Owners) (entries : Array Entry) (R : Nat → Prop)
    (active ids : List Nat) (v : Visit) (new : List Nat) : Prop where
  tracks : Tracks entries (new ++ ids) v
  scheduled : Scheduled owners entries (new ++ ids)
  inactive : ∀ id ∈ new, id ∉ active
  reached : ∀ id ∈ new, R id

theorem tracks_empty (entries : Array Entry) : Tracks entries [] (Visit.mk ∅ []) where
  seen := by simp
  size := by simp
  nodup := List.nodup_nil
  bound := by simp
  order := rfl

private theorem grows_nil {owners : Owners} {entries : Array Entry} {R : Nat → Prop}
    {active ids : List Nat} {v : Visit} (tracks : Tracks entries ids v)
    (scheduled : Scheduled owners entries ids) : Grows owners entries R active ids v [] :=
  ⟨tracks, scheduled, by simp, by simp⟩

private theorem foldlM_grows {owners : Owners} {entries : Array Entry} {R : Nat → Prop}
    {fuel : Nat} {active : List Nat}
    (step : ∀ {v v' : Visit} {name : Name} {ids : List Nat},
      visit owners entries fuel active v name = some v' → Tracks entries ids v →
      Scheduled owners entries ids → (∀ id, owners[name]? = some id → R id) →
      ∃ new, Grows owners entries R active ids v' new ∧
        ∃ id ∈ new ++ ids, owners[name]? = some id) :
    ∀ (names : List Name) {v v' : Visit} {ids : List Nat},
      names.foldlM (visit owners entries fuel active) v = some v' → Tracks entries ids v →
      Scheduled owners entries ids → (∀ n ∈ names, ∀ id, owners[n]? = some id → R id) →
      ∃ new, Grows owners entries R active ids v' new ∧
        ∀ n ∈ names, ∃ id ∈ new ++ ids, owners[n]? = some id
  | [], v, v', ids, h, tracks, scheduled, _ => by
    obtain rfl : v = v' := Option.some.inj h
    exact ⟨[], grows_nil tracks scheduled, by simp⟩
  | n :: names, v, v', ids, h, tracks, scheduled, reach => by
    rw [List.foldlM_cons] at h
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨new₁, grown₁, id₁, mem₁, owner₁⟩ :=
      step first tracks scheduled (reach n (List.mem_cons_self ..))
    obtain ⟨new₂, grown₂, owned₂⟩ := foldlM_grows step names rest grown₁.tracks grown₁.scheduled
      (fun m hm => reach m (List.mem_cons_of_mem _ hm))
    refine ⟨new₂ ++ new₁, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [List.append_assoc] using grown₂.tracks
    · simpa [List.append_assoc] using grown₂.scheduled
    · intro id hid
      rcases List.mem_append.mp hid with h | h
      · exact fun bad => grown₂.inactive id h bad
      · exact grown₁.inactive id h
    · intro id hid
      rcases List.mem_append.mp hid with h | h
      · exact grown₂.reached id h
      · exact grown₁.reached id h
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨id₁, by rw [List.append_assoc]; exact List.mem_append_right _ mem₁, owner₁⟩
      · obtain ⟨id, hid, owner⟩ := owned₂ m hm
        exact ⟨id, by rw [List.append_assoc]; exact hid, owner⟩

/-- One successful visit keeps the schedule invariant. The visited name's
owner is scheduled afterwards, and every new entry satisfies any predicate
that holds at the visited owner and is closed under dependency edges. -/
theorem visit_grows {owners : Owners} {entries : Array Entry} {R : Nat → Prop}
    (closed : ∀ id e, R id → entries[id]? = some e → ∀ n ∈ Entry.deps e,
      ∀ id', owners[n]? = some id' → R id') :
    ∀ (fuel : Nat) {active : List Nat} {v v' : Visit} {name : Name} {ids : List Nat},
      visit owners entries fuel active v name = some v' → Tracks entries ids v →
      Scheduled owners entries ids → (∀ id, owners[name]? = some id → R id) →
      ∃ new, Grows owners entries R active ids v' new ∧
        ∃ id ∈ new ++ ids, owners[name]? = some id
  | 0, _, _, _, _, _, h, _, _, _ => by
    rw [visit] at h
    cases h
  | fuel + 1, active, v, v', name, ids, h, tracks, scheduled, reach => by
    rw [visit] at h
    obtain ⟨id, owner, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hit
      obtain rfl : v = v' := Option.some.inj h
      exact ⟨[], grows_nil tracks scheduled, id, (tracks.seen id).mp hit, owner⟩
    · rename_i miss
      obtain ⟨_, guarded, h⟩ := Option.bind_eq_some_iff.mp h
      have inactive : id ∉ active := by
        simpa using (Option.guard_eq_some' _).mp guarded
      obtain ⟨e, entry, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨mid, walked, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      have rid := reach id owner
      obtain ⟨new, grown, owned⟩ := foldlM_grows (fun h => visit_grows closed fuel h)
        (Entry.deps e) walked tracks scheduled
        (fun n hn id' owner' => closed id e rid entry n hn id' owner')
      have notNew : id ∉ new := fun h => grown.inactive id h (List.mem_cons_self ..)
      have notOld : id ∉ ids := fun h => miss ((tracks.seen id).mpr h)
      have fresh : id ∉ new ++ ids := fun h => (List.mem_append.mp h).elim notNew notOld
      refine ⟨id :: new, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, grown.scheduled⟩, ?_, ?_⟩,
        id, List.mem_cons_self .., owner⟩
      · intro x
        show ((Visit.seen mid).insert id).contains x = true ↔ x ∈ id :: (new ++ ids)
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, grown.tracks.seen x,
          List.mem_cons]
        exact or_congr_left eq_comm
      · show ((Visit.seen mid).insert id).size = (id :: (new ++ ids)).length
        have absent : id ∉ Visit.seen mid := fun mem =>
          fresh ((grown.tracks.seen id).mp (Std.HashSet.mem_iff_contains.mp mem))
        rw [Std.HashSet.size_insert, ite_eq_right absent, grown.tracks.size, List.length_cons]
      · exact List.nodup_cons.mpr ⟨fresh, grown.tracks.nodup⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (Array.getElem?_eq_some_iff.mp entry).1
        · exact grown.tracks.bound x hx
      · show Entry.decl e :: Visit.order mid = (id :: (new ++ ids)).map (declAt entries)
        rw [List.map_cons, grown.tracks.order, declAt_eq entry]
      · intro e' entry' n dep
        obtain rfl : e = e' := Option.some.inj (entry.symm.trans entry')
        exact owned n dep
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact inactive
        · exact fun bad => grown.inactive x hx (List.mem_cons_of_mem _ bad)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact rid
        · exact grown.reached x hx

/-- A successful fold of visits from the empty state schedules a duplicate-free
list of entries, newest first. Each root name is owned by a scheduled entry,
and each scheduled entry follows the owners of its dependencies. -/
theorem foldlM_visit_grows {owners : Owners} {entries : Array Entry} {R : Nat → Prop}
    (closed : ∀ id e, R id → entries[id]? = some e → ∀ n ∈ Entry.deps e,
      ∀ id', owners[n]? = some id' → R id')
    {fuel : Nat} {active : List Nat} {names : List Name} {v v' : Visit} {ids : List Nat}
    (h : names.foldlM (visit owners entries fuel active) v = some v')
    (tracks : Tracks entries ids v) (scheduled : Scheduled owners entries ids)
    (reach : ∀ n ∈ names, ∀ id, owners[n]? = some id → R id) :
    ∃ new, Grows owners entries R active ids v' new ∧
      ∀ n ∈ names, ∃ id ∈ new ++ ids, owners[n]? = some id :=
  foldlM_grows (fun h => visit_grows closed fuel h) names h tracks scheduled reach

end VLean.EndToEnd.Encoder
