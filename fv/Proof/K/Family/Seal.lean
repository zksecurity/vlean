import Proof.K.Family.Seal.Reads

/-! What an active seal of an ordinary staged block says about the block.

Every accepted `adm-family-block` row comes with one `adm-family` row for each
index of its block and, for each of these, a `family-ctor` row for each index
of the member's constructor array. The arrays of the block are the lists of
the entries of these rows, and the recursive, erasable, large and K flags are
the stated functions of them. Conversely every active member row lies in the
block that is sealed at its rank, and every active constructor row reads the
entries of the constructor that the block lists at its position. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member)
open Judgment.Normal (Active record)
open Judgment.Application (Store)
open Arrays (readArray)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}

/-- A member row of a block, with its trace index, and its constructor rows in
order. -/
structure Entry where
  row : Nat × Frame
  ctors : List (Nat × Frame)

/-- The rows of the block that `r` seals. -/
structure Rows (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (r : Frame) (es : List Entry) : Prop where
  members : Members key params pvs traces events r (es.map Entry.row)
  constructors : ∀ e ∈ es, Constructors key params pvs traces events e.row.2 e.ctors

private theorem choose_all {α β : Type} {p : α → β → Prop} (xs : List α) (h : ∀ x ∈ xs, ∃ y, p x y) :
    ∃ zs : List (α × β), zs.map Prod.fst = xs ∧ ∀ z ∈ zs, p z.1 z.2 := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨zs, map, all⟩ := ih fun z mem => h z (by simp [mem])
    exact ⟨(x, y) :: zs, by simp [map], by simpa using ⟨hy, fun a b mem => all (a, b) mem⟩⟩

theorem Members.row {r : Frame} {ms : List (Nat × Frame)} (h : Members key params pvs traces events r ms)
    {i : Nat} {e : Nat × Frame} (at_ : ms[i]? = some e) :
    Row key params pvs traces events member e.1 e.2 ∧ (cell e.2.cur 89).val = i ∧
      valuesAt e.2 memberContext = valuesAt r sealContext :=
  h.path.at rfl (j := e.1) (r := e.2) at_

theorem Constructors.row {r : Frame} {ks : List (Nat × Frame)}
    (h : Constructors key params pvs traces events r ks) {i : Nat} {e : Nat × Frame} (at_ : ks[i]? = some e) :
    Row key params pvs traces events ctor e.1 e.2 ∧ (cell e.2.cur 163).val = i ∧
      valuesAt e.2 ctorContext = valuesAt r familyContext :=
  h.chain.at rfl (j := e.1) (r := e.2) at_

/-- Every active seal has its member rows, and each its constructor rows. -/
theorem rows_of_seal (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (block : Row key params pvs traces events group j r) :
    ∃ es, Rows key params pvs traces events r es := by
  obtain ⟨ms, members⟩ := members_of_seal batch checked block
  obtain ⟨zs, map, all⟩ := choose_all (p := fun e ks => Constructors key params pvs traces events e.2 ks) ms
    fun e mem => by
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
      exact constructors_of_member batch checked (members.row at_).1
  refine ⟨zs.map fun z => ⟨z.1, z.2⟩, ?_, ?_⟩
  · rw [List.map_map]
    exact (show zs.map (Entry.row ∘ fun z => ⟨z.1, z.2⟩) = ms from map) ▸ members
  · intro e mem
    obtain ⟨z, inside, rfl⟩ := List.mem_map.mp mem
    exact all z inside

/-! ## Equal columns of rows with one context -/

private theorem context_at {r r' : Frame} {cols cols' : List Nat} (same : valuesAt r cols = valuesAt r' cols')
    (n : Nat) {a b : Nat} (ha : cols[n]? = some a) (hb : cols'[n]? = some b) : cell r.cur a = cell r'.cur b := by
  have := congrArg (fun l : List F => l[n]?) same
  simpa [valuesAt, ha, hb] using this

/-- The arrays of the block are the lists of the entries that the rows read. -/
structure Lists (d : Decoders) (traces : List (Option Trace)) (r : Frame) (es : List Entry) : Prop where
  formers : ids traces (cell r.cur 19) = es.map fun e => cell e.row.2.cur 101
  recursors : ids traces (cell r.cur 77) = es.map fun e => cell e.row.2.cur 303
  motives : ids traces (cell r.cur 46) = es.map fun e => cell e.row.2.cur 166
  ctors : ∀ e ∈ es, ids traces (cell e.row.2.cur 62) = e.ctors.map fun k => cell k.2.cur 87
  rules : ∀ e ∈ es, ids traces (cell e.row.2.cur 334) = e.ctors.map fun k => cell k.2.cur 368
  minors : ids traces (cell r.cur 39) = es.flatMap fun e => e.ctors.map fun k => cell k.2.cur 209
  former_terms : readArray d traces (cell r.cur 19) = es.map fun e => .const (d.slot (cell e.row.2.cur 29)) []
  recursor_terms : readArray d traces (cell r.cur 77) =
    es.map fun e => .const (d.slot (cell e.row.2.cur 233)) []
  ctor_terms : ∀ e ∈ es, readArray d traces (cell e.row.2.cur 62) =
    e.ctors.map fun k => .const (d.slot (cell k.2.cur 166)) []

theorem Rows.entry {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es) {i : Nat}
    {e : Entry} (at_ : es[i]? = some e) :
    Row key params pvs traces events member e.row.1 e.row.2 ∧ (cell e.row.2.cur 89).val = i ∧
      valuesAt e.row.2 memberContext = valuesAt r sealContext :=
  h.members.row (by rw [List.getElem?_map, at_]; rfl)

theorem Rows.lists {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es)
    (store : Store key params pvs heights traces events d) (get : Arrays.checkGet key = true)
    (levels : d.readLevels = Arrays.readLevels traces) {j : Nat}
    (block : Row key params pvs traces events group j r) : Lists d traces r es := by
  have reads : ∀ {i : Nat} {e : Entry}, es[i]? = some e → MemberReads d traces e.row.2 :=
    fun at_ => member_reads store get levels (h.entry at_).1
  have size : es.length = (cell r.cur 23).val := by simpa using h.members.length
  have recs := block.active.column (col := 81) (rhs := .cur 23) (by decide)
  have mots := block.active.column (col := 50) (rhs := .cur 23) (by decide)
  simp only [total] at recs mots
  have formers : ids traces (cell r.cur 19) = es.map fun e => cell e.row.2.cur 101 := by
    refine eq_map ((ids_length store block.active (by decide)).trans size.symm) fun i e at_ => ?_
    have read := (reads at_).former_at
    rwa [(h.entry at_).2.1, context_at (h.entry at_).2.2 0 rfl rfl] at read
  have recursors : ids traces (cell r.cur 77) = es.map fun e => cell e.row.2.cur 303 := by
    refine eq_map ((ids_length store block.active (by decide)).trans (recs ▸ size.symm)) fun i e at_ => ?_
    have read := (reads at_).recursor_at
    rwa [(h.entry at_).2.1, context_at (h.entry at_).2.2 1 rfl rfl] at read
  have motives : ids traces (cell r.cur 46) = es.map fun e => cell e.row.2.cur 166 := by
    refine eq_map ((ids_length store block.active (by decide)).trans (mots ▸ size.symm)) fun i e at_ => ?_
    have read := (reads at_).motive_at
    rwa [(h.entry at_).2.1, context_at (h.entry at_).2.2 5 rfl rfl] at read
  have inner : ∀ e ∈ es, (∀ {i : Nat} {k : Nat × Frame}, e.ctors[i]? = some k → CtorReads d traces k.2 ∧ (cell k.2.cur 163).val = i ∧
      valuesAt k.2 ctorContext = valuesAt e.row.2 familyContext) := fun e mem i k at_ =>
    have got := (h.constructors e mem).row at_
    ⟨ctor_reads store get levels got.1, got.2⟩
  have ctors : ∀ e ∈ es, ids traces (cell e.row.2.cur 62) = e.ctors.map fun k => cell k.2.cur 87 := by
    intro e mem
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    refine eq_map ((reads at_).ctors_length.trans (h.constructors e mem).length.symm) fun n k at' => ?_
    obtain ⟨read, index, same⟩ := inner e mem at'
    have read := read.ctor_at
    rwa [index, context_at same 10 rfl rfl] at read
  have rules : ∀ e ∈ es, ids traces (cell e.row.2.cur 334) = e.ctors.map fun k => cell k.2.cur 368 := by
    intro e mem
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    refine eq_map ((reads at_).rhses_length.trans (h.constructors e mem).length.symm) fun n k at' => ?_
    obtain ⟨read, index, same⟩ := inner e mem at'
    have read := read.rhs_at
    rwa [index, context_at same 12 rfl rfl] at read
  have counts : ∀ e ∈ es, e.ctors.length = count e.row.2 := fun e mem => (h.constructors e mem).length
  refine ⟨formers, recursors, motives, ctors, rules, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_def]
    have sums : ∀ l : List Entry, (∀ e ∈ l, e ∈ es) →
        ((l.map fun e => e.ctors.map fun k => cell k.2.cur 209).map List.length).sum =
          ((l.map Entry.row).map fun e => count e.2).sum := by
      intro l sub
      rw [List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun e mem => by simp [counts e (sub e mem)])
    refine eq_flatten ?_ fun i n l x at_ at' => ?_
    · rw [sums es fun _ mem => mem, ids_length store block.active (by decide)]
      exact h.members.minors store.batch store.arrays
    · rw [List.getElem?_map, Option.map_eq_some_iff] at at_
      obtain ⟨e, at_, rfl⟩ := at_
      rw [List.getElem?_map, Option.map_eq_some_iff] at at'
      obtain ⟨k, at', rfl⟩ := at'
      obtain ⟨read, index, same⟩ := inner e (List.mem_of_getElem? at_) at'
      have read := read.minor_at
      have offset := h.members.offset store.batch store.arrays (i := i) (j := e.row.1) (m := e.row.2)
        (by rw [List.getElem?_map, at_]; rfl)
      rw [index, context_at same 11 rfl rfl, context_at same 9 rfl rfl, offset,
        context_at (h.entry at_).2.2 6 rfl rfl] at read
      rw [← List.map_take, sums _ fun e mem => List.mem_of_mem_take mem, List.map_take]
      exact read
  · rw [readArray, show Arrays.Kind.expr.read traces (cell r.cur 19) = _ from formers, List.map_map]
    refine List.map_congr_left fun e mem => ?_
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    exact (reads at_).former
  · rw [readArray, show Arrays.Kind.expr.read traces (cell r.cur 77) = _ from recursors, List.map_map]
    refine List.map_congr_left fun e mem => ?_
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    exact (reads at_).recursor
  · intro e mem
    rw [readArray, show Arrays.Kind.expr.read traces (cell e.row.2.cur 62) = _ from ctors e mem, List.map_map]
    refine List.map_congr_left fun k inside => ?_
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
    exact (inner e mem at_).1.ctor

/-! ## The conditions of the block -/

/-- The constructor rows of the block, in the order of its minor premises. -/
def allCtors (es : List Entry) : List (Nat × Frame) := es.flatMap Entry.ctors

private theorem count_ctors {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es) :
    ((es.map Entry.row).map fun e => count e.2).sum = (allCtors es).length := by
  rw [allCtors, List.length_flatMap, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e mem => (h.constructors e mem).length.symm)

/-- The flags of the seal over all its constructors: `c 120` recursive,
`c 121` erasable, `c 36` large elimination, `c 43` the number of minor
premises. The level of the block is `c 29`. -/
structure Flags (traces : List (Option Trace)) (r : Frame) (es : List Entry) : Prop where
  nonempty : es ≠ []
  size : es.length = (cell r.cur 23).val
  minors : (allCtors es).length = (cell r.cur 43).val
  recursive : cell r.cur 120 = 1 ↔ ∃ k ∈ allCtors es, Recursive k.2
  erasable : cell r.cur 121 = 1 ↔ ∀ k ∈ allCtors es, Erasable k.2
  large_bit : cell r.cur 36 = 0 ∨ cell r.cur 36 = 1
  large : cell r.cur 36 = 1 ↔ Core.positive (Levels.read traces (cell r.cur 29)) = true ∨
    (es.length = 1 ∧ (allCtors es = [] ∨ ∃ k, allCtors es = [k] ∧ Erasable k.2))

theorem Rows.flags {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (level : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true) {j : Nat}
    (block : Row key params pvs traces events group j r) : Flags traces r es := by
  have facts := seal_facts batch checked level block
  have size : es.length = (cell r.cur 23).val := by simpa using h.members.length
  have minors : (allCtors es).length = (cell r.cur 43).val := by
    rw [h.members.minors batch arrays, count_ctors h]
  have erasable : cell r.cur 121 = 1 ↔ ∀ k ∈ allCtors es, Erasable k.2 := by
    rw [h.members.flags.2]
    simp only [allCtors, List.mem_flatMap, List.mem_map]
    constructor
    · rintro all k ⟨e, mem, inside⟩
      exact (h.constructors e mem).flags.2.1.mp (all _ ⟨e, mem, rfl⟩) k inside
    · rintro all _ ⟨e, mem, rfl⟩
      exact (h.constructors e mem).flags.2.1.mpr fun k inside => all k ⟨e, mem, inside⟩
  refine ⟨?_, size, minors, ?_, erasable, facts.large_bit, ?_⟩
  · rintro rfl
    exact absurd size (by simpa using (Nat.ne_of_gt facts.nonempty).symm)
  · rw [h.members.flags.1]
    simp only [allCtors, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨e, mem, rfl⟩, on⟩
      obtain ⟨k, inside, on⟩ := (h.constructors e mem).flags.1.mp on
      exact ⟨k, ⟨e, mem, inside⟩, on⟩
    · rintro ⟨k, ⟨e, mem, inside⟩, on⟩
      exact ⟨_, ⟨e, mem, rfl⟩, (h.constructors e mem).flags.1.mpr ⟨k, inside, on⟩⟩
  · rw [facts.large, ← size, ← minors, erasable, List.length_eq_zero_iff,
      List.length_eq_one_iff (l := allCtors es)]
    refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
    constructor
    · rintro ⟨⟨k, one⟩, all⟩
      exact ⟨k, one, all k (by simp [one])⟩
    · rintro ⟨k, one, on⟩
      exact ⟨⟨k, one⟩, by simpa [one] using on⟩

/-- The parts of the block context that a member row shares with its seal, and
its own conditions. `c 235` and `c 31` are the universe counts of the
recursor and of the inductive type, and `c 86` is the K flag. -/
structure Placed (traces : List (Option Trace)) (r : Frame) (es : List Entry) (e : Entry) : Prop where
  facts : MemberFacts traces e.row.2
  rank : cell e.row.2.cur 372 = cell r.cur 90
  first : cell e.row.2.cur 76 = cell r.cur 26
  ready : cell e.row.2.cur 257 = cell r.cur 74
  params : cell e.row.2.cur 219 = cell r.cur 53
  level : cell e.row.2.cur 117 = cell r.cur 29
  large : cell e.row.2.cur 124 = cell r.cur 36
  universes : cell e.row.2.cur 235 = cell e.row.2.cur 31 + cell r.cur 36
  isK : cell e.row.2.cur 86 = 1 ↔ (Levels.read traces (cell r.cur 29)).isZero = true ∧ es = [e] ∧
    ∃ k, e.ctors = [k] ∧ Nullary k.2

theorem Rows.placed {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es)
    (store : Store key params pvs heights traces events d) (level : Levels.checkAir key = true) {j : Nat}
    (block : Row key params pvs traces events group j r) {e : Entry} (mem : e ∈ es) : Placed traces r es e := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨row, _, same⟩ := h.entry at_
  have facts := member_facts store.batch level row
  have ctors := h.constructors e mem
  have large := context_at same 8 rfl rfl
  have sort := context_at same 7 rfl rfl
  have size : (cell e.row.2.cur 26).val = es.length := by
    rw [← ids_length store row.active (start := 22) (by decide), context_at same 0 rfl rfl,
      ids_length store block.active (start := 19) (by decide)]
    simpa using h.members.length.symm
  refine ⟨facts, context_at same 12 rfl rfl, context_at same 10 rfl rfl, context_at same 11 rfl rfl,
    context_at same 2 rfl rfl, sort, large, large ▸ facts.universes, ?_⟩
  rw [facts.isK, sort, size, ← ctors.length.trans (show _ = count e.row.2 from rfl), ctors.flags.2.2,
    List.length_eq_one_iff, List.length_eq_one_iff]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro ⟨x, rfl⟩
      rw [List.mem_singleton.mp mem]
    · exact fun one => ⟨e, one⟩
  · constructor
    · rintro ⟨⟨k, one⟩, all⟩
      exact ⟨k, one, all k (by simp [one])⟩
    · rintro ⟨k, one, on⟩
      exact ⟨⟨k, one⟩, by simpa [one] using on⟩

/-- The same for a constructor row and the member row it belongs to. -/
structure Owned (r : Frame) (e : Entry) (k : Frame) : Prop where
  facts : CtorFacts k
  rank : cell k.cur 424 = cell r.cur 90
  ready : cell k.cur 317 = cell r.cur 74
  former : cell k.cur 38 = cell e.row.2.cur 29
  recursor : cell k.cur 293 = cell e.row.2.cur 233
  universes : cell k.cur 168 = cell e.row.2.cur 31

theorem owned (batch : Batch key params pvs heights traces events) {r : Frame} {e : Entry} {i j : Nat} {k : Frame}
    (member_ : Row key params pvs traces events member i e.row.2)
    (outer : valuesAt e.row.2 memberContext = valuesAt r sealContext)
    (row : Row key params pvs traces events ctor j k)
    (same : valuesAt k ctorContext = valuesAt e.row.2 familyContext) : Owned r e k := by
  have facts := ctor_facts row
  have former := context_at same 6 rfl rfl
  have left := row.active.record (bus := 7) (start := 38) (width := 24) (by decide)
  have right := member_.active.record (bus := 7) (start := 29) (width := 24) (by decide)
  obtain ⟨_, balance, ext⟩ := batch.balance
  rw [show L.cols k.cur 38 24 = cell k.cur 38 :: L.cols k.cur 39 23 from rfl, former] at left
  have fields := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext (by decide : 7 ∈ _)
    left (show ((7, cell e.row.2.cur 29 :: L.cols e.row.2.cur 30 23), (1 : F)) ∈ events from right)
  have split : ∀ (f : Frame) n, L.cols f.cur n 23 =
      cell f.cur n :: cell f.cur (n + 1) :: L.cols f.cur (n + 2) 21 := fun _ _ => rfl
  rw [split, split, List.cons.injEq, List.cons.injEq] at fields
  have arity : cell k.cur 40 = cell e.row.2.cur 31 := fields.2.1
  exact ⟨facts, (context_at same 21 rfl rfl).trans (context_at outer 12 rfl rfl),
    (context_at same 20 rfl rfl).trans (context_at outer 11 rfl rfl), former, context_at same 7 rfl rfl,
    facts.universes.trans arity⟩

/-! ## Every active row lies in its block -/

/-- A member row at the rank of the seal is the entry at its index. -/
theorem Rows.member_listed {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es) {j : Nat}
    {m : Frame} (row : Row key params pvs traces events member j m) (rank : cell m.cur 372 = cell r.cur 90) :
    ∃ e, es[(cell m.cur 89).val]? = some e ∧ e.row = (j, m) := by
  have at_ := h.members.complete row rank
  rwa [List.getElem?_map, Option.map_eq_some_iff] at at_

/-- A constructor row at the rank of the seal has the context of the member at
its index `c 148`, and the row that the block lists at `c 163` reads the same
constructor, rule and minor premise. The chain is a lookup, so the listed row
may be a copy with another trace index. -/
theorem Rows.ctor_listed {r : Frame} {es : List Entry} (h : Rows key params pvs traces events r es)
    (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (levels : d.readLevels = Arrays.readLevels traces) {i j : Nat} {k : Frame}
    (block : Row key params pvs traces events group i r) (row : Row key params pvs traces events ctor j k)
    (rank : cell k.cur 424 = cell r.cur 90) :
    ∃ e l, es[(cell k.cur 148).val]? = some e ∧ e.ctors[(cell k.cur 163).val]? = some l ∧
      valuesAt k ctorContext = valuesAt e.row.2 familyContext ∧ Owned r e k ∧
      cell k.cur 87 = cell l.2.cur 87 ∧ cell k.cur 368 = cell l.2.cur 368 ∧
      cell k.cur 209 = cell l.2.cur 209 ∧ cell k.cur 166 = cell l.2.cur 166 := by
  obtain ⟨j', m, row', same, _⟩ := member_of_ctor store.batch checked row
  obtain ⟨e, at_, eq⟩ := h.member_listed row' ((context_at same 21 rfl rfl).trans rank)
  obtain rfl : e.row.2 = m := congrArg Prod.snd eq
  rw [context_at same 8 rfl rfl] at at_
  have mem := List.mem_of_getElem? at_
  have lists := h.lists store get levels block
  have read := ctor_reads store get levels row
  have first := read.ctor_at
  rw [← context_at same 10 rfl rfl, lists.ctors e mem, List.getElem?_map, Option.map_eq_some_iff] at first
  obtain ⟨l, at', entry⟩ := first
  have second := read.rhs_at
  rw [← context_at same 12 rfl rfl, lists.rules e mem, List.getElem?_map, at'] at second
  obtain ⟨row'', index, same'⟩ := (h.constructors e mem).row at'
  have both := (ctor_reads store get levels row'').minor_at
  have third := read.minor_at
  rw [index, context_at same' 11 rfl rfl, context_at same' 9 rfl rfl, context_at same 11 rfl rfl,
    context_at same 9 rfl rfl] at both
  exact ⟨e, l, at_, at', same.symm, owned store.batch row' (h.entry at_).2.2 row same.symm, entry.symm,
    (Option.some.inj second).symm, Option.some.inj (third.symm.trans both),
    slot_of_entry store.batch row row'' entry.symm⟩

/-! ## The block of a seal -/

/-- The whole content of an active seal row at `r`. -/
structure Block (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) (r : Frame) (es : List Entry) : Prop where
  rows : Rows key params pvs traces events r es
  seal_ : SealFacts traces events r
  isPublic : cell r.cur 117 = 0
  lists : Lists d traces r es
  flags : Flags traces r es
  placed : ∀ e ∈ es, Placed traces r es e
  owned : ∀ e ∈ es, ∀ k ∈ e.ctors, Owned r e k.2
  member_listed : ∀ {j m}, Row key params pvs traces events member j m → cell m.cur 372 = cell r.cur 90 →
    ∃ e, es[(cell m.cur 89).val]? = some e ∧ e.row = (j, m)
  ctor_listed : ∀ {j k}, Row key params pvs traces events ctor j k → cell k.cur 424 = cell r.cur 90 →
    ∃ e l, es[(cell k.cur 148).val]? = some e ∧ e.ctors[(cell k.cur 163).val]? = some l ∧
      valuesAt k ctorContext = valuesAt e.row.2 familyContext ∧ Owned r e k ∧
      cell k.cur 87 = cell l.2.cur 87 ∧ cell k.cur 368 = cell l.2.cur 368 ∧
      cell k.cur 209 = cell l.2.cur 209 ∧ cell k.cur 166 = cell l.2.cur 166

theorem block_of_seal (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (levels : d.readLevels = Arrays.readLevels traces) {j : Nat} {r : Frame}
    (block : Row key params pvs traces events group j r) :
    ∃ es, Block key params pvs d traces events r es := by
  obtain ⟨es, rows⟩ := rows_of_seal store.batch checked block
  refine ⟨es, rows, seal_facts store.batch checked level block, seal_public store.batch checked block,
    rows.lists store get levels block, rows.flags store.batch checked level store.arrays block,
    fun e mem => rows.placed store level block mem, fun e mem k inside => ?_, rows.member_listed,
    fun row rank => rows.ctor_listed store checked get levels block row rank⟩
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp inside
  have entry := rows.entry at_
  have got := (rows.constructors e mem).row at'
  exact Seal.owned store.batch entry.1 entry.2.2 got.1 got.2.2

/-- Every active member row lies in the block of a seal at its rank. -/
theorem block_of_member (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (levels : d.readLevels = Arrays.readLevels traces) {j : Nat} {m : Frame}
    (row : Row key params pvs traces events member j m) :
    ∃ i r es e, Row key params pvs traces events group i r ∧ Block key params pvs d traces events r es ∧
      es[(cell m.cur 89).val]? = some e ∧ e.row = (j, m) := by
  obtain ⟨i, r, block, same⟩ := seal_of_member store.batch checked row
  obtain ⟨es, whole⟩ := block_of_seal store checked get level levels block
  obtain ⟨e, at_, eq⟩ := whole.member_listed row (context_at same 12 rfl rfl)
  exact ⟨i, r, es, e, block, whole, at_, eq⟩

/-- Every active constructor row belongs to the block of a seal at its rank. -/
theorem block_of_ctor (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (levels : d.readLevels = Arrays.readLevels traces) {j : Nat} {k : Frame}
    (row : Row key params pvs traces events ctor j k) :
    ∃ i r es, Row key params pvs traces events group i r ∧ Block key params pvs d traces events r es ∧
      cell k.cur 424 = cell r.cur 90 := by
  obtain ⟨_, m, row', same, _⟩ := member_of_ctor store.batch checked row
  obtain ⟨i, r, block, outer⟩ := seal_of_member store.batch checked row'
  obtain ⟨es, whole⟩ := block_of_seal store checked get level levels block
  exact ⟨i, r, es, block, whole, (context_at same 21 rfl rfl).symm.trans (context_at outer 12 rfl rfl)⟩

end VLean.K.Family.Seal
