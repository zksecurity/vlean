import Proof.K.Nested.Publication.Entries

/-! The block root opens to the ordered members of the header tables.

The root hashes a header `[52, nu, nP, k]` and one digest for each member. A
member's digest hashes `[53, nCtors]`, then the name and the type digest of
the member, then those of each of its constructors. Every one of these records
is a name in the slot record of the table entry at the same position, and a
type digest that bus 55 gives for the entry's type inside this block. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on eq need natural)
open Judgment.Normal (Active)
open Header (Row hdr member scalars Recovers Tables MemData CtorData header_read ofNat_val val_ofNat succ_val)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The committed record of one constant: its name, the digest of its type
relative to the block, and the axioms of its type. -/
structure Commit where
  name : Digest
  type : Digest
  axioms : F

def Commit.blocks (e : Commit) : List Digest := [e.name, e.type]

/-- The record belongs to this slot. The name is in the unit slot record, and
the two other fields are the answers to unit requests for the slot's type. -/
structure Commits (events : List Event) (b kind slot type : F) (e : Commit) : Prop where
  record : ∃ arity rank address, SlotAt events slot kind arity type rank e.name address
  relative : ((55, b :: type :: e.type), (1 : F)) ∈ events
  axiomSet : ((78, [b, type, e.axioms]), (1 : F)) ∈ events
  nameWidth : e.name.length = 8

/-- Axiom unions from `a` over the sets of a list, in order. -/
inductive Joins (events : List Event) (a : F) : List F → F → Prop
  | nil : Joins events a [] a
  | snoc {xs : List F} {prior x out : F} : Joins events a xs prior →
      ((38, [out, prior, x, 0]), (1 : F)) ∈ events → Joins events a (xs ++ [x]) out

/-- The digest of a member commits to the member and its constructors in order. -/
def MemberOpens (log : Log) (events : List Event) (b : F) (x : MemData) (state : Digest × F) : Prop :=
  ∃ (e : Commit) (es : List Commit), Commits events b 4 x.slot x.type e ∧
    List.Forall₂ (fun (y : CtorData) => Commits events b 5 y.slot y.type) x.ctors es ∧
    Absorb log zero ([53, ofNat x.ctors.length, 0, 0, 0, 0, 0, 0] :: (e :: es).flatMap Commit.blocks) state.1 ∧
    Joins events e.axioms (es.map Commit.axioms) state.2

/-- The block root commits to the scalars and the members of the tables in
order, and `axioms` is the union of the members' axiom sets. -/
def RootOpens (log : Log) (events : List Event) (r : Frame) (T : Tables) (root : Digest) (axioms : F) : Prop :=
  ∃ states : List (Digest × F),
    List.Forall₂ (MemberOpens log events (cell r.cur 56)) T.members states ∧
    Absorb log zero ([52, cell r.cur 136, cell r.cur 121, ofNat T.members.length, 0, 0, 0, 0] ::
      states.map Prod.fst) root ∧
    Joins events 0 (states.map Prod.snd) axioms

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ R xs ys) (last : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

theorem take_succ {α : Type} {xs : List α} {n : Nat} {x : α} (at_ : xs[n]? = some x) :
    xs.take (n + 1) = xs.take n ++ [x] := by
  rw [List.take_add_one, at_]
  rfl

/-- The parts of a chain message: its key, a digest and an axiom set. -/
theorem split_state {xs ys : List F} {d e : Digest} {a b : F} (h : xs ++ d ++ [a] = ys ++ e ++ [b])
    (keys : xs.length = ys.length) (digests : d.length = e.length) : xs = ys ∧ d = e ∧ a = b := by
  obtain ⟨front, last⟩ := List.append_inj h (by simp [keys, digests])
  obtain ⟨key, state⟩ := List.append_inj front keys
  exact ⟨key, state, (List.cons.inj last).1⟩

@[simp] theorem rowDigest_length (r : Frame) (start : Nat) : (rowDigest r start).length = 8 := by
  simp [rowDigest]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {j : Nat} {T : Tables}

/-- The state of a constructor chain at `n` commits to the member and to its
first `n` constructors. -/
theorem ctors_open (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
    {t n axioms : F} {state : Digest} (len : state.length = 8)
    (sent : ((410, [cell r.cur 56, cell r.cur 80, t, n] ++ state ++ [axioms]), (1 : F)) ∈ events) :
    ∃ x, T.members[t.val]? = some x ∧ n.val ≤ x.ctors.length ∧ ∃ (e : Commit) (es : List Commit),
      Commits events (cell r.cur 56) 4 x.slot x.type e ∧
      List.Forall₂ (fun (y : CtorData) => Commits events (cell r.cur 56) 5 y.slot y.type) (x.ctors.take n.val) es ∧
      Absorb log zero ([53, ofNat x.ctors.length, 0, 0, 0, 0, 0, 0] :: (e :: es).flatMap Commit.blocks) state ∧
      Joins events e.axioms (es.map Commit.axioms) axioms := by
  have header := header_checked checked
  generalize size : n.val = m
  induction m using Nat.strong_induction_on generalizing n state axioms with
  | ind m ih =>
  obtain ⟨rule, among, r', live, msg⟩ := ctor_state batch checked sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [specCtorNil, member, List.map_append, List.map_cons, List.map_nil, digest_total, total] at msg
    obtain ⟨keys, rfl, rfl⟩ := split_state msg rfl (by simp [len])
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨block, first, index, rfl⟩ := keys
    have read := live.request (bus := 226)
      (message := [c 56, c 72, c 129, c 105, c 78, c 75, c 132, c 152]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, index] at read
    obtain ⟨x, at_, slot, _, count, _⟩ := tables.member_read batch header h read
    have record := slot_at live (start := 105) (by decide)
    have kind := live.column (col := 106) (rhs := k 4) (by decide)
    simp only [total] at kind
    rw [kind, ← slot] at record
    have type := (record.agrees batch (member_slot batch header h tables at_).2).1
    have rel := live.request (bus := 55) (message := [c 56, c 108] ++ digest 163) (by decide)
    have axs := live.request (bus := 78) (message := [c 56, c 108, c 141]) (by decide)
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, type] at rel axs
    rw [type] at record
    have head := opened live (state := 171) compress (fields := [k 53, c 75, k 0, k 0, k 0, k 0, k 0, k 0])
      rfl (by decide)
    have name := compressed live (left := 171) (right := 113) (out := 179) compress (by decide)
    have last := compressed live (left := 179) (right := 163) (out := 187) compress (by decide)
    simp only [List.map_cons, List.map_nil, total] at head
    subst size
    refine ⟨x, at_, Nat.zero_le _, ⟨rowDigest r' 113, rowDigest r' 163, cell r'.cur 141⟩, [],
      ⟨⟨_, _, _, record⟩, rel, axs, rowDigest_length _ _⟩, .nil, ?_, .nil⟩
    rw [count, ofNat_val, copy_eq live (dst := 195) (src := 187) (by decide)]
    exact .step head (.step name (.step last .done))
  · simp only [specCtorStep, member, List.map_append, List.map_cons, List.map_nil, digest_total, total] at msg
    obtain ⟨keys, rfl, rfl⟩ := split_state msg rfl (by simp [len])
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨block, first, index, rfl⟩ := keys
    have next := succ_val (live.natBound (col := 117) (by decide))
    have prior := live.request (bus := 410) (message := [c 56, c 114, c 169, c 117] ++ digest 193 ++ [c 158])
      (by decide)
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first, index] at prior
    obtain ⟨x, at_, _, e, es, own, ctors, chain, joins⟩ :=
      ih _ (by omega) (rowDigest_length _ _) prior rfl
    have read := live.request (bus := 227)
      (message := [c 56, c 114, c 169, c 117, c 63, c 131, c 87, c 96]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, index] at read
    obtain ⟨x', y, at', ctorAt, slot, _⟩ := tables.ctor_read batch header h read
    cases Option.some.inj (at'.symm.trans at_)
    have record := slot_at live (start := 63) (by decide)
    have kind := live.column (col := 64) (rhs := k 5) (by decide)
    simp only [total] at kind
    rw [kind, ← slot] at record
    have ctorAt' : x.ctors[(cell r'.cur 117).val]? = some y := ctorAt
    have type := (record.agrees batch (Header.ctor_facts batch header h tables at_ ctorAt').slot).1
    have rel := live.request (bus := 55) (message := [c 56, c 66] ++ digest 185) (by decide)
    have axs := live.request (bus := 78) (message := [c 56, c 66, c 172]) (by decide)
    have union := live.request (bus := 38) (message := [c 120, c 158, c 172, k 0]) (by decide)
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, type] at rel axs union
    rw [type] at record
    have name := compressed live (left := 193) (right := 71) (out := 201) compress (by decide)
    have last := compressed live (left := 201) (right := 185) (out := 209) compress (by decide)
    have below := (List.getElem?_eq_some_iff.mp ctorAt').1
    subst size
    refine ⟨x, at_, by omega, e, es ++ [⟨rowDigest r' 71, rowDigest r' 185, cell r'.cur 172⟩], own, ?_, ?_, ?_⟩
    · rw [next, take_succ ctorAt']
      exact forall₂_snoc ctors ⟨⟨_, _, _, record⟩, rel, axs, rowDigest_length _ _⟩
    · rw [copy_eq live (dst := 217) (src := 209) (by decide), ← List.cons_append, List.flatMap_append,
        ← List.cons_append]
      have longer := Literals.absorb_snoc (Literals.absorb_snoc chain name) last
      simpa only [List.append_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, Commit.blocks,
        List.cons_append, List.nil_append] using longer
    · rw [List.map_append]
      exact .snoc joins union

/-- The block array of the header row has as many entries as there are members. -/
theorem block_length (batch : Batch key params pvs heights traces events)
    (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
    {r' : Frame} {start : Nat} (block : cell r'.cur start = cell r.cur 56)
    (record : ((5, L.cols r'.cur start 7), (1 : F)) ∈ events) :
    cell r'.cur (start + 4) = ofNat T.members.length := by
  have own := h.active.record (bus := 5) (start := 56) (width := 7) (by decide)
  have size := h.active.column (col := 60) (rhs := c 99) (by decide)
  simp only [total] at size
  change ((5, cell r'.cur start :: L.cols r'.cur (start + 1) 6), (1 : F)) ∈ events at record
  change ((5, cell r.cur 56 :: L.cols r.cur 57 6), (1 : F)) ∈ events at own
  rw [block] at record
  have same := record_agree batch (by decide) record own
  have at_ := congrArg (fun l : List F => l[3]?) same
  change some (cell r'.cur (start + 4)) = some (cell r.cur 60) at at_
  rw [Option.some.inj at_, size, tables.members_length, ofNat_val]

/-- The state of the member chain at `i` commits to the first `i` members. -/
theorem members_open (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
    {i offset axioms : F} {state : Digest} (len : state.length = 8)
    (sent : ((409, [cell r.cur 56, cell r.cur 80, i, offset] ++ state ++ [axioms]), (1 : F)) ∈ events) :
    i.val ≤ T.members.length ∧ ∃ states : List (Digest × F),
      List.Forall₂ (MemberOpens log events (cell r.cur 56)) (T.members.take i.val) states ∧
      Absorb log zero ([52, cell r.cur 136, cell r.cur 121, ofNat T.members.length, 0, 0, 0, 0] ::
        states.map Prod.fst) state ∧
      Joins events 0 (states.map Prod.snd) axioms := by
  have header := header_checked checked
  generalize size : i.val = m
  induction m using Nat.strong_induction_on generalizing i offset state axioms with
  | ind m ih =>
  obtain ⟨rule, among, r', live, msg⟩ := member_state batch checked sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [specNil, member, List.map_append, List.map_cons, List.map_nil, digest_total, total] at msg
    obtain ⟨keys, rfl, rfl⟩ := split_state msg rfl (by simp [len])
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨block, first, rfl, _⟩ := keys
    have read := header_read batch header h (live.request (bus := 222)
      (message := [c 56, c 63, c 102, c 99, c 84, c 72, c 69, c 87, c 75, c 93, c 78, c 81, c 90, c 96, c 105,
        c 111, c 66, c 108]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, nu, np, _⟩ := read
    have length := block_length batch h tables block
      (live.record (bus := 5) (start := 56) (width := 7) (by decide))
    have head := opened live (state := 118) compress
      (fields := [k 52, c 99, c 84, c 60, k 0, k 0, k 0, k 0]) rfl (by decide)
    simp only [List.map_cons, List.map_nil, total, nu, np, length] at head
    subst size
    refine ⟨Nat.zero_le _, [], .nil, ?_, .nil⟩
    rw [copy_eq live (dst := 126) (src := 118) (by decide)]
    exact .step head .done
  · simp only [specMember, member, List.map_append, List.map_cons, List.map_nil, digest_total, total] at msg
    obtain ⟨keys, rfl, rfl⟩ := split_state msg rfl (by simp [len])
    simp only [List.cons.injEq, and_true] at keys
    obtain ⟨block, first, rfl, _⟩ := keys
    have next := succ_val (live.natBound (col := 132) (by decide))
    have prior := live.request (bus := 409) (message := [c 56, c 63, c 132, c 94] ++ digest 155 ++ [c 97])
      (by decide)
    have last := live.request (bus := 410) (message := [c 56, c 63, c 132, c 77] ++ digest 163 ++ [c 66])
      (by decide)
    have read := live.request (bus := 226) (message := [c 56, c 63, c 132, c 108, c 91, c 77, c 135, c 144])
      (by decide)
    have union := live.request (bus := 38) (message := [c 80, c 97, c 66, k 0]) (by decide)
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at prior last read union
    obtain ⟨_, states, members, chain, joins⟩ := ih _ (by omega) (rowDigest_length _ _) prior rfl
    obtain ⟨x, at_, _, _, count, _⟩ := tables.member_read batch header h read
    obtain ⟨x', at', _, e, es, own, ctors, opened_, sets⟩ :=
      ctors_open batch checked compress h tables (rowDigest_length _ _) last
    cases Option.some.inj (at'.symm.trans at_)
    rw [← count, List.take_length] at ctors
    have call := compressed live (left := 155) (right := 163) (out := 171) compress (by decide)
    have below := (List.getElem?_eq_some_iff.mp at_).1
    subst size
    refine ⟨by omega, states ++ [(rowDigest r' 163, cell r'.cur 66)], ?_, ?_, ?_⟩
    · rw [next, take_succ at_]
      exact forall₂_snoc members ⟨e, es, own, ctors, opened_, sets⟩
    · rw [List.map_append, ← List.cons_append]
      exact Literals.absorb_snoc chain call
    · rw [List.map_append]
      exact .snoc joins union

/-- A block root that a checked row requests at the key of a header opens to
the tables of this header. -/
theorem root_opens (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
    {axioms : F} {root : Digest} (len : root.length = 8)
    (sent : ((411, [cell r.cur 56, cell r.cur 80] ++ root ++ [axioms]), (1 : F)) ∈ events) :
    RootOpens log events r T root axioms := by
  obtain ⟨r', live, msg⟩ := root_state batch checked sent
  simp only [specRoot, member, List.map_append, List.map_cons, List.map_nil, digest_total, total] at msg
  obtain ⟨keys, rfl, rfl⟩ := split_state msg rfl (by simp [len])
  simp only [List.cons.injEq, and_true] at keys
  obtain ⟨block, first⟩ := keys
  have state := live.request (bus := 409) (message := [c 67, c 74, c 71, c 77] ++ digest 80 ++ [c 56]) (by decide)
  have length := block_length batch h tables block (live.record (bus := 5) (start := 67) (width := 7) (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at state
  obtain ⟨_, states, members, chain, joins⟩ :=
    members_open batch checked compress h tables (rowDigest_length _ _) state
  have full : (cell r'.cur 71).val = T.members.length := by
    rw [length, tables.members_length, ofNat_val]
  rw [full, List.take_length] at members
  exact ⟨states, members, chain, joins⟩

end VLean.K.Nested.Publication
