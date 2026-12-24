import Proof.K.Nested.Formation.Names.Slots

/-! The K flag of the recursors of a nested block.

The interface of a recursor starts with a header of eight words. The word after
the universe count, the parameters, the indices, the motives and the minors is
the K flag, and the number of rules follows it. The row that publishes a
recursor exports the interface digest, and the row that computes the head
writes zero as the flag. So the flag that the exported digest commits to is
false for each recursor, also for the recursors of the original members. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Names
open Swirl J0 Expressions ExportCore GroupedExport
open Judgment.Normal (Active)
open Publication (publishType publishAux)
open Header (Row hdr Recovers Tables RecData)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables} {arena : Nat → Vector F 8} {isK : Nat → Bool}

/-- The interface digest that a publication row gives for the recursor at `i`. -/
def InterfaceInfo (params : Array F) (events : List Event) (b f i : F) (info : Digest) : Prop :=
  ∃ ra, (Active params events publishType ra ∧ cell ra.cur 67 = b ∧ cell ra.cur 118 = f ∧
      cell ra.cur 121 = i ∧ rowDigest ra 321 = info) ∨
    (Active params events publishAux ra ∧ cell ra.cur 67 = b ∧ cell ra.cur 107 = f ∧
      cell ra.cur 110 = i ∧ rowDigest ra 303 = info)

/-- The two digests are the interface digests in the export of the recursors. -/
theorem exported_info : routes.all (fun route => route.air != 242 ||
    (route.occurrence != 184 || route.gateCol == 52 && (match route.computation with
      | .chain _ _ (.row info) _ _ => info == 321
      | _ => false)) &&
    (route.occurrence != 176 || route.gateCol == 53 && (match route.computation with
      | .chain _ _ (.row info) _ _ => info == 303
      | _ => false))) = true := by decide

/-- The K flag that an interface digest commits to: word 6 of its header. -/
noncomputable def recordFlag (log : Log) (info : Digest) : Bool :=
  ((blocks log info).headD []).getD 6 0 != 0

/-- The interface of a recursor with K flag `flag` under the name of its slot. -/
def Interface (log : Log) (events : List Event) (slot flag : F) (info : Digest) : Prop :=
  ∃ (name type : Digest) (rules : List Digest) (arity numParams numIndices motives minors count : F),
    SlotName events slot name ∧
    Absorb log zero ([70, arity, numParams, numIndices, motives, minors, flag, count] :: name :: type :: rules) info

theorem Interface.flag_eq (good : ¬Bad log) {slot flag : F} {info : Digest}
    (h : Interface log events slot flag info) : recordFlag log info = (flag != 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, opened⟩ := h
  rw [recordFlag, blocks_of_absorb good opened]
  rfl

/-- `isK` gives to each original member the flag in the interface digest of its
recursor. The block of the tables applies `isK` to the index of the inductive type. -/
def ReadsFlags (log : Log) (params : Array F) (events : List Event) (d : Decoders) (r : Frame) (T : Tables)
    (isK : Nat → Bool) : Prop :=
  ∀ {i : Nat} {m}, T.members[i]? = some m → ∀ {info},
    InterfaceInfo params events (cell r.cur 56) (cell r.cur 80) (ofNat i) info →
      isK (d.slot m.slot) = recordFlag log info

section Rows
variable (batch : Batch key params pvs heights traces events)
  (checked : Publication.checkInventory key = true) (nested : Nested.checkInventory key = true)
  (compress : UnitCompressLogged log events) (h : Row key params pvs traces events hdr j r)
  (tables : Recovers key params pvs traces events r T)
include batch checked h tables

/-- Every recursor of the tables has an interface digest. -/
theorem info_of_entry {i : Nat} (below : i < T.recs.length) :
    ∃ info, InterfaceInfo params events (cell r.cur 56) (cell r.cur 80) (ofNat i) info := by
  obtain ⟨ra, start⟩ := Publication.recursor_rows batch checked h tables below
  rcases start with ⟨live, block, first, same⟩ | ⟨live, block, first, same⟩
  · exact ⟨_, ra, .inl ⟨live, block, first, same, rfl⟩⟩
  · exact ⟨_, ra, .inr ⟨live, block, first, same, rfl⟩⟩

include nested compress in
/-- The interface digest opens to a header with a zero K flag and to the name
in the slot record of the recursor. -/
theorem interface_of_info (replay : SetupReplay arena params log) {i : Nat} {x : RecData}
    (at_ : T.recs[i]? = some x) {info : Digest}
    (given : InterfaceInfo params events (cell r.cur 56) (cell r.cur 80) (ofNat i) info) :
    Interface log events x.slot 0 info := by
  have origin : ∃ s a r0 out, HeadRow key params events (cell r.cur 56) (cell r.cur 80) (ofNat i) s a r0 out ∧
      ∃ rules, Absorb log (rowDigest r0 (s.head.state + 16)) rules info := by
    obtain ⟨ra, ⟨live, block, first, same, rfl⟩ | ⟨live, block, first, same, rfl⟩⟩ := given
    · have last := live.request (bus := 413)
        (message := [c 67, c 118, c 121, c 181, c 160] ++ Publication.digest 321)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.nil_append, List.map_cons, Publication.digest_total, total, block,
        first, same] at last
      exact headRow_of_inner batch nested compress last
    · have last := live.request (bus := 413)
        (message := [c 67, c 107, c 110, c 170, c 149] ++ Publication.digest 303)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.nil_append, List.map_cons, Publication.digest_total, total, block,
        first, same] at last
      exact headRow_of_inner batch nested compress last
  obtain ⟨s, a, r0, out, row, rules, chain⟩ := origin
  obtain ⟨named, _⟩ := row.slotName batch checked compress replay h tables at_
  have inv : s.check a = true := row.answer.checked
  simp only [Nested.Start.check, Bool.and_eq_true] at inv
  have head := head_of_row inv.1.1.2 row.answer.accepted row.answer.included row.answer.live compress
  have opened := absorb_append head.blocks chain
  have known := row.known
  simp only [Nested.starts, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · exact ⟨_, _, rules, _, _, _, _, _, _, named, opened⟩
  · exact ⟨_, _, rules, _, _, _, _, _, _, named, opened⟩

include nested compress in
theorem recordFlag_false (replay : SetupReplay arena params log) (good : ¬Bad log) {i : Nat} {x : RecData}
    (at_ : T.recs[i]? = some x) {info : Digest}
    (given : InterfaceInfo params events (cell r.cur 56) (cell r.cur 80) (ofNat i) info) :
    recordFlag log info = false :=
  (interface_of_info batch checked nested compress h tables replay at_ given).flag_eq good

include nested compress in
/-- Flags read from the interface digests are false on the original members. -/
theorem ReadsFlags.false (reads : ReadsFlags log params events d r T isK)
    (replay : SetupReplay arena params log) (good : ¬Bad log) {i : Nat} {m : Header.MemData}
    (memAt : T.members[i]? = some m) : isK (d.slot m.slot) = false := by
  have below := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp memAt).1 (Publication.members_le h tables)
  obtain ⟨info, given⟩ := info_of_entry batch checked h tables below
  exact (reads memAt given).trans
    (recordFlag_false batch checked nested compress h tables replay good (List.getElem?_eq_getElem below) given)

include nested compress in
/-- The constant function reads the flags, so the caller can always use it. -/
theorem readsFlags_false (replay : SetupReplay arena params log) (good : ¬Bad log) :
    ReadsFlags log params events d r T fun _ => false := by
  intro i m memAt info given
  have below := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp memAt).1 (Publication.members_le h tables)
  exact (recordFlag_false batch checked nested compress h tables replay good
    (List.getElem?_eq_getElem below) given).symm

end Rows

end VLean.K.Nested.Formation.Names
