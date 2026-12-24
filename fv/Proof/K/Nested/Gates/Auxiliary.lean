import Proof.K.Nested.Gates.Requests
import Proof.K.Nested.View.DataRanks
import Proof.K.Nested.View.Collections
import Proof.K.Nested.Occur.Rows
import Proof.K.Nested.Apps.Rows
import Proof.K.Judgment.Projection.Tail
import Proof.K.Spine
import Proof.Families.NestedCompilerHeads

/-! NpAuxAll: the loop over the auxiliary recursors.

The loop reads, for every auxiliary recursor, its source record on bus 238,
its entry of the recursor table and its closed rule table on bus 239. The
rows behind these records (`np-header-aux`, `np-header-auxrule`) fix the
major domain of the recursor and the constructor of every rule. With the
meaning of the inductive and constructor records of the earlier blocks this
gives the `auxRules` clause of the relaxed certificate. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Gates
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open LevelNorm (Member need natural on eq)
open Judgment.Normal (Active provider_of_request)
open Judgment.Application (Store)
open Header (splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b f : F}

/-! ## The loop -/

/-- The requests for one auxiliary recursor: its source record, its entry of
the recursor table, and its rule table closed at the number of its rules. The
index `at_` is the sum of the member count and the auxiliary index. -/
def Sourced (events : List Event) (b f members a : F) : Prop :=
  ∃ m np nc slot ni tgt nr ty cls gty, Sent events 238 [b, f, a, m, np, nc] ∧
    Sent events 228 [b, f, a + members, slot, ni, tgt, nr, ty, cls, gty] ∧ Sent events 239 [b, f, a, nr]

/-- `NpAuxAll(n)` at the key of a header row: every auxiliary recursor below
`n` has its requests, at the member count of the header. -/
theorem auxAll_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true) {j : Nat} {r : Frame}
    (row : Header.Row key params pvs traces events Header.hdr j r) {n : F}
    (sent : Sent events 417 [cell r.cur 56, cell r.cur 80, n]) :
    ∀ a : F, a.val < n.val → Sourced events (cell r.cur 56) (cell r.cur 80) (cell r.cur 99) a := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, s, live, msg⟩ :=
      provider_of_request batch (checkedBus checked (bus := 417) (rows := bus417) (by simp [buses])) (by decide) sent
    simp only [bus417, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at msg
      simp only [total, List.cons.injEq, and_true] at msg
      obtain ⟨block, first, rfl⟩ := msg
      subst size
      intro a lt
    · exact (Nat.not_lt_zero _ lt).elim
    · have next := valAddOne (live.natBound (col := 56) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · refine ih _ (by omega : (cell s.cur 56).val < _) ?_ rfl a below
        rw [← block, ← first]
        exact live.request (bus := 417) (message := [c 59, c 66, c 56]) (by decide)
      · rw [Fin.ext same]
        have read := Header.header_read batch header row (live.request (bus := 222)
          (message := [c 59, c 66, c 135, c 132, c 117, c 81, c 78, c 120, c 108, c 126, c 111, c 114, c 123, c 129,
            c 192, c 198, c 75, c 195]) (by decide)) first
        simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
        have count : cell s.cur 78 = cell r.cur 99 := read.2.2.2.2.2.2.1
        rw [← block, ← first, ← count]
        exact ⟨_, _, _, _, _, _, _, _, _, _,
          live.request (bus := 238) (message := [c 59, c 66, c 56, c 84, c 72, c 69]) (by decide),
          live.request (bus := 228) (message := [c 59, c 66, c 56 +ₑ c 78, c 156, c 150, c 180, c 153, c 183,
            c 138, c 141]) (by decide),
          live.request (bus := 239) (message := [c 59, c 66, c 56, c 153]) (by decide)⟩

/-- The requests for one auxiliary rule. -/
def RuleSourced (events : List Event) (b f members a n : F) : Prop :=
  ∃ ctor m np nc nf rhs gen rank, Sent events 238 [b, f, a, m, np, nc] ∧
    Sent events 229 [b, f, a + members, n, ctor, nf, rhs, gen] ∧ Sent events 86 [ctor, m, n] ∧
    Sent events 85 [ctor, np, nf, rank] ∧ rank.val < f.val

/-- A rule table closed at `n` has the requests of every rule below `n`. -/
theorem auxRules_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true)
    (ranks : View.checkDataRanks key = true) {j : Nat} {r : Frame}
    (row : Header.Row key params pvs traces events Header.hdr j r) {a n : F}
    (sent : Sent events 239 [cell r.cur 56, cell r.cur 80, a, n]) :
    ∀ i : F, i.val < n.val → RuleSourced events (cell r.cur 56) (cell r.cur 80) (cell r.cur 99) a i := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, s, live, msg⟩ :=
      provider_of_request batch (checkedBus checked (bus := 239) (rows := bus239) (by simp [buses])) (by decide) sent
    simp only [bus239, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at msg
      simp only [total, List.cons.injEq, and_true] at msg
      obtain ⟨block, first, rfl, rfl⟩ := msg
      subst size
      intro i lt
    · exact (Nat.not_lt_zero _ lt).elim
    · have next := valAddOne (live.natBound (col := 111) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · refine ih _ (by omega : (cell s.cur 111).val < _) ?_ rfl i below
        rw [← block, ← first]
        exact live.request (bus := 239) (message := [c 59, c 90, c 56, c 111]) (by decide)
      · rw [Fin.ext same]
        have read := Header.header_read batch header row (live.request (bus := 222)
          (message := [c 59, c 90, c 174, c 171, c 156, c 117, c 114, c 159, c 144, c 165, c 147, c 153, c 162, c 168,
            c 177, c 192, c 108, c 180]) (by decide)) first
        simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
        have count : cell s.cur 114 = cell r.cur 99 := read.2.2.2.2.2.2.1
        have data := live.request (bus := 85) (message := [c 66, c 105, c 150, c 204]) (by decide)
        have small := View.data_rank batch ranks (.inr rfl)
          (pre := [cell s.cur 66, cell s.cur 105, cell s.cur 150]) data
        have less := View.earlier live (first := 199) (q := c 204) (lo := 205) (by decide) small
        have own : cell s.cur 199 = cell s.cur 90 := live.column (rhs := c 90) (by decide)
        rw [own] at less
        rw [← block, ← first, ← count]
        exact ⟨_, _, _, _, _, _, _, _,
          live.request (bus := 238) (message := [c 59, c 90, c 56, c 120, c 105, c 102]) (by decide),
          live.request (bus := 229) (message := [c 59, c 90, c 56 +ₑ c 114, c 111, c 66, c 150, c 183, c 93])
            (by decide),
          live.request (bus := 86) (message := [c 66, c 120, c 111]) (by decide), data, less⟩

/-! ## The source record -/

/-- The major premise of a recursor type: a constant applied to arguments,
after the prefix and the indices. -/
def Major (type : VLean.Expr) (depth head : Nat) : Prop :=
  ∃ dom body us args, PiTail type depth (.pi dom body) ∧ Spine dom (.const head us) args

theorem Major.head_unique {type : VLean.Expr} {depth head head' : Nat} (left : Major type depth head)
    (right : Major type depth head') : head = head' := by
  have det : ∀ {e : VLean.Expr} {n : Nat} {t t' : VLean.Expr}, PiTail e n t → PiTail e n t' → t = t' := by
    intro e n t t' h
    induction h with
    | pi_tail_nil => intro h'; cases h'; rfl
    | pi_tail_step _ _ _ _ _ ih => intro h'; cases h' with | pi_tail_step _ _ _ _ prev => exact ih prev
  obtain ⟨dom, body, us, args, tail, spine⟩ := left
  obtain ⟨dom', body', us', args', tail', spine'⟩ := right
  cases det tail tail'
  cases (Core.Families.Nested.spine_det spine spine').1
  rfl

/-- What `np-header-aux` states about auxiliary recursor `a`. -/
structure Source (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (T : Header.Tables) (a m np nc : F) (x : Header.RecData) : Prop where
  entry : T.recs[(cell r.cur 99).val + a.val]? = some x
  major : Major (readExpr d traces x.type) ((cell r.cur 176).val + x.numIndices.val) (d.slot m)
  outside : d.slot m ∉ T.members.map (d.slot ·.slot)
  rules : x.rules.length = nc.val
  data : ∃ ni recursion rank, Sent events 84 [m, np, ni, nc, recursion, rank] ∧
    rank.val < (cell r.cur 80).val

private theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

/-- The readings of the helper buses that the source row uses. -/
structure HelperReads (events : List Event) (d : Decoders) (traces : List (Option Trace)) : Prop where
  tails : Judgment.Projection.ReadsPiTail d traces events
  spines : Spine.ReadsSpine d traces events
  members : Occur.IndMemberReads events d.slot (Arrays.readArray d traces)

theorem source_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true)
    (ranks : View.checkDataRanks key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (reads : HelperReads events d traces)
    {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : Header.Recovers key params pvs traces events r T) {a m np nc : F}
    (sent : Sent events 238 [cell r.cur 56, cell r.cur 80, a, m, np, nc]) :
    ∃ x, Source events d traces r T a m np nc x := by
  obtain ⟨m', among, s, live, msg⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 238) (rows := bus238) (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _, _, _, _, _] = _ at msg
  simp only [total, List.cons.injEq, and_true] at msg
  obtain ⟨block, first, rfl, rfl, rfl, rfl⟩ := msg
  have read := Header.header_read store.batch header row (live.request (bus := 222)
    (message := [c 66, c 94, c 193, c 190, c 172, c 133, c 130, c 175, c 160, c 184, c 163, c 169, c 181, c 187,
      c 196, c 226, c 127, c 199]) (by decide)) first
  simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
  have count : cell s.cur 130 = cell r.cur 99 := read.2.2.2.2.2.2.1
  have prefix_ : cell s.cur 196 = cell r.cur 176 := read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have entry := live.request (bus := 228)
    (message := [c 66, c 94, c 56 +ₑ c 130, c 202, c 166, c 242, c 178, c 245, c 82, c 109]) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, first] at entry
  obtain ⟨x, at_, _, indices, _, rules, type, _⟩ := tables.rec_read store.batch header row entry
  have index : (cell s.cur 56 + cell s.cur 130).val = (cell r.cur 99).val + (cell s.cur 56).val := by
    rw [add_val (live.natBound (col := 56) (by decide)) (live.natBound (col := 130) (by decide)), count,
      Nat.add_comm]
  rw [index] at at_
  have depth : (cell s.cur 166 + cell s.cur 196).val = (cell r.cur 176).val + x.numIndices.val := by
    rw [add_val (live.natBound (col := 166) (by decide)) (live.natBound (col := 196) (by decide)), prefix_,
      indices, Nat.add_comm]
  refine ⟨x, at_, ?_, ?_, ?_, ?_⟩
  · have tail := reads.tails (live.request (bus := 105) (message := [c 245, c 166 +ₑ c 196, c 233]) (by decide))
    have spine := reads.spines (live.request (bus := 15) (message := [c 85, c 118, c 59]) (by decide))
    simp only [total] at tail spine
    have pi := store.pi (live.expr (start := 233) (by decide)) (live.column (rhs := k 6) (by decide))
    have dom : cell s.cur 235 = cell s.cur 85 := live.column (rhs := c 85) (by decide)
    obtain ⟨_, value, ht, hx, hy, _⟩ := Apps.expr_at store live (start := 118) (by decide)
    have tag : cell s.cur 119 = 3 := live.column (rhs := k 3) (by decide)
    have slot : cell s.cur 120 = cell s.cur 136 := live.column (rhs := c 136) (by decide)
    rw [depth, ← type, pi, dom] at tail
    rw [show readExpr d traces (cell s.cur 118) = .const (d.slot (cell s.cur 136)) (d.readLevels (cell s.cur 121)) by
      simp [value, construct, ht, hx, hy, tag, slot]] at spine
    exact ⟨_, _, _, _, tail, spine⟩
  · intro mem
    obtain ⟨y, among, same⟩ := List.mem_map.mp mem
    obtain ⟨t, memAt⟩ := List.mem_iff_getElem?.mp among
    have former := (Header.member_facts store header get reader row tables memAt).former
    have out := reads.members (live.request (bus := 46) (message := [c 136, c 66, k 0]) (by decide))
    simp only [total] at out
    have inside : (Occur.constantSlots (Arrays.readArray d traces (cell s.cur 66))).contains
        (d.slot (cell s.cur 136)) = true := by
      rw [List.contains_iff_mem, ← same, block]
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? former, rfl⟩
    rw [inside] at out
    exact absurd out (by decide)
  · rw [rules]
    exact congrArg Fin.val (live.column (col := 178) (rhs := c 97) (by decide))
  · have data := live.request (bus := 84) (message := [c 136, c 103, c 100, c 97, c 106, c 267]) (by decide)
    have small := View.data_rank store.batch ranks (.inl rfl)
      (pre := [cell s.cur 136, cell s.cur 103, cell s.cur 100, cell s.cur 97, cell s.cur 106]) data
    have less := View.earlier live (first := 260) (q := c 267) (lo := 268) (by decide) small
    have own : cell s.cur 260 = cell s.cur 94 := live.column (rhs := c 94) (by decide)
    rw [own, first] at less
    exact ⟨_, _, _, data, less⟩

/-! ## The certificate clause -/

/-- The earlier blocks behind the source records of the block `(b, f)`. For a
slot with a source record (bus 238), its inductive record of rank below `f`
(bus 84) names a member of a group, with the number of parameters of the
group and the number of constructors of the member. For a constructor of this
slot (bus 86), its record of rank below `f` (bus 85) is an entry of the
preceding declarations. `ctors` and `arity` are tables by address, so two
records of one address agree. Records of other slots are not restricted. -/
structure SourceReads (events : List Event) (d : Decoders) (before : Context) (groups : List SourceGroup)
    (ctors : Nat → List Constant) (arity : Nat → Nat) (b f : F) : Prop where
  member : ∀ {a id np ni nc recursion rank}, Sent events 238 [b, f, a, id, np, nc] →
    Sent events 84 [id, np, ni, nc, recursion, rank] → rank.val < f.val →
    np.val = arity (d.slot id) ∧ ∃ g ∈ groups, ∃ m ∈ g.members,
      m.former.index = d.slot id ∧ m.ctors = ctors (d.slot id) ∧ g.numParams = np.val ∧ m.ctors.length = nc.val
  position : View.CtorPositions events d ctors
  constructor : ∀ {a m np nc id n nf rank}, Sent events 238 [b, f, a, m, np, nc] →
    Sent events 86 [id, m, n] → Sent events 85 [id, np, nf, rank] → rank.val < f.val →
    ∃ q, before.2.ctorData (d.slot id) np.val nf.val q

/-- The `auxRules` clause for one public block. -/
def AuxRules (before : Context) (groups : List SourceGroup) (p : PublicBlock) : Prop :=
  ∀ a ∈ p.auxiliary, ∃ g ∈ groups, ∃ m ∈ g.members, ∃ dom body us args,
    PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index us) args ∧
    m.former.index ∉ p.original.members.map (·.former.index) ∧
    a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
    ∀ (j : Nat) row x, a.rules[j]? = some row → m.ctors[j]? = some x →
      ∃ q, before.2.ctorData x.index g.numParams row.numFields q

/-- The original formers of the public block are the member slots. -/
theorem publicBlock_formers {T : Header.Tables} {r : Frame} (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (sizes : T.members.length ≤ T.recs.length) :
    (T.publicBlock d traces r names isK).original.members.map (·.former.index) = T.members.map (d.slot ·.slot) := by
  simp only [Header.Tables.publicBlock]
  generalize T.members = xs at sizes ⊢
  generalize T.recs = ys at sizes ⊢
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd sizes (by simp)
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih ys (by simpa using sizes)]
      rfl

/-- **The auxiliary gate.** A closed `NpAuxAll` at the auxiliary count of the
header gives the `auxRules` clause for the public block of the tables. -/
theorem auxRules_of_released (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true)
    (ranks : View.checkDataRanks key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (reads : HelperReads events d traces)
    {before : Context} {groups : List SourceGroup} {ctors : Nat → List Constant} {arity : Nat → Nat}
    {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : Header.Recovers key params pvs traces events r T) (gates : Released events r)
    (sources : SourceReads events d before groups ctors arity (cell r.cur 56) (cell r.cur 80))
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) :
    AuxRules before groups (T.publicBlock d traces r names isK) := by
  have facts := Header.header_facts store row
  have aB := row.active.natBound (col := 112) (by decide)
  have kB := row.active.natBound (col := 99) (by decide)
  intro entry mem
  simp only [Header.Tables.publicBlock] at mem
  obtain ⟨x, among, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp among
  rw [List.getElem?_drop, tables.members_length] at at_
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  rw [tables.recs_length, facts.numRecs] at inside
  have lt : i < (cell r.cur 112).val := by omega
  obtain ⟨a, rfl⟩ : ∃ a : F, a.val = i := ⟨⟨i, lt.trans (cell r.cur 112).isLt⟩, rfl⟩
  have index : (a + cell r.cur 99).val = (cell r.cur 99).val + a.val := by
    rw [add_val (lt.trans aB) kB, Nat.add_comm]
  -- The source record of the auxiliary recursor.
  obtain ⟨m, np, nc, _, _, _, nr, _, _, _, source, record_, closed⟩ :=
    auxAll_of_request store.batch checked header row gates.aux a lt
  obtain ⟨x', info⟩ := source_of_request store checked header ranks get reader reads row tables source
  cases Option.some.inj (at_.symm.trans info.entry)
  obtain ⟨x', at', _, _, _, count, _⟩ := tables.rec_read store.batch header row record_
  rw [index, at_] at at'
  cases Option.some.inj at'
  obtain ⟨_, _, _, data, earlier⟩ := info.data
  obtain ⟨arityEq, g, mg, s, ms, former, list, paramsEq, length⟩ := sources.member source data earlier
  -- Every rule names the constructor of the member at its index.
  have rule {n : Nat} {y : Header.RuleData} (ruleAt : x.rules[n]? = some y) :
      ∃ z, s.ctors[n]? = some z ∧ z.index = d.slot y.ctor ∧
        ∃ q, before.2.ctorData (d.slot y.ctor) g.numParams y.numFields.val q := by
    have small : n < nr.val := count ▸ (List.getElem?_eq_some_iff.mp ruleAt).1
    obtain ⟨o, rfl⟩ : ∃ o : F, o.val = n := ⟨⟨n, small.trans nr.isLt⟩, rfl⟩
    obtain ⟨ctor, m', np', nc', nf, rhs, gen, rank, source', rule_, owner, data', earlier'⟩ :=
      auxRules_of_request store.batch checked header ranks row closed o small
    obtain ⟨x', y', at', ruleAt', rfl, rfl, _⟩ := tables.rule_read store.batch header row rule_
    rw [index, at_] at at'
    cases Option.some.inj at'
    cases Option.some.inj (ruleAt.symm.trans ruleAt')
    obtain ⟨x', info'⟩ := source_of_request store checked header ranks get reader reads row tables source'
    cases Option.some.inj (at_.symm.trans info'.entry)
    have same : d.slot m = d.slot m' := info.major.head_unique info'.major
    obtain ⟨_, _, _, data'', earlier''⟩ := info'.data
    have params' : np'.val = np.val := by
      rw [(sources.member source' data'' earlier'').1, arityEq, same]
    obtain ⟨z, at', slot⟩ := sources.position owner
    obtain ⟨q, constructor⟩ := sources.constructor source' owner data' earlier'
    rw [params', ← paramsEq] at constructor
    refine ⟨z, ?_, slot, q, constructor⟩
    rw [list, same]
    exact at'
  obtain ⟨dom, body, us, args, tail, spine⟩ := info.major
  have members : (T.publicBlock d traces r names isK).original.members.map (·.former.index) =
      T.members.map (d.slot ·.slot) := publicBlock_formers names isK (by
    rw [tables.members_length, tables.recs_length, facts.numRecs]
    omega)
  refine ⟨g, mg, s, ms, dom, body, us, args, ?_, former ▸ spine, ?_, ?_, ?_⟩
  · rw [Header.publicBlock_recPrefix names isK store header get reader row tables]
    exact tail
  · rw [members, former]
    exact info.outside
  · simp only [Header.RecData.record, List.map_map]
    have sizes : x.rules.length = s.ctors.length := info.rules.trans length.symm
    apply List.ext_getElem (by simpa using sizes)
    intro n h h'
    simp only [List.length_map] at h
    obtain ⟨z, at', slot, _⟩ := rule (List.getElem?_eq_getElem h)
    simp only [List.getElem_map, Function.comp_apply, Header.RuleData.record, ← slot]
    rw [(List.getElem?_eq_some_iff.mp at').2]
  · intro n rule_ z ruleAt ctorAt
    simp only [Header.RecData.record, List.getElem?_map, Option.map_eq_some_iff] at ruleAt
    obtain ⟨y, ruleAt, rfl⟩ := ruleAt
    obtain ⟨z', at', slot, data'⟩ := rule ruleAt
    cases Option.some.inj (ctorAt.symm.trans at')
    rw [slot]
    exact data'

end VLean.K.Nested.Gates
