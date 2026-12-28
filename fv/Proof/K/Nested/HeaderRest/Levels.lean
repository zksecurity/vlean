import Proof.K.Nested.HeaderRest.Facts
import Proof.K.Nested.Levels.Rows
import Proof.K.Nested.Typing.Encoding

/-! The level arrays of the header.

The header row requests `LevelParams` (bus 48) for its three level arrays.
The relation has two rules in production AIR 220. It says that the array is
the list of the parameters from a start index. The array lengths are header
constraints, so the three arrays are determined. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions
open LevelNorm (Member need natural eq on)
open Judgment.Normal (Active record provider_of_request)
open Judgment.Application (Store)
open Header (hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat}

/-- `lparams` at the empty array: `us` 15, `start` 12. -/
def levelNil : Member :=
  { air := 220, selector := 2, mult := 98, bus := 48, message := [c 15, c 12]
    zeros := [on 2 (c 16)], reads := [record 2 6 15 6], splits := [natural 2 12] }

/-- `lparams` at `us` 28 with prefix 12, last level 21 and `start` 18. -/
def levelSnoc : Member :=
  { air := 220, selector := 3, mult := 99, bus := 48, message := [c 28, c 18]
    zeros := [eq 3 29 (k 1), eq 3 30 (c 12), eq 3 31 (c 21), eq 3 22 (k 1), eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32)]
    reads := [record 3 6 28 6, record 3 4 21 7, need 3 48 [c 12, c 18]], splits := [natural 3 18] }

def levelMembers : List Member := [levelNil, levelSnoc]

def checkLevelParams (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 48 levelMembers

/-- The parameters `start, …, start + n - 1`. -/
def levelRange (start n : Nat) : List Level := (List.range n).map fun i => .param (i + start)

/-- A unit request on `LevelParams` reads consecutive parameters. -/
theorem levelParams_of_request (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (level : K.Levels.checkAir key = true)
    (inventory : checkLevelParams key = true) {us start : F} (sent : ((48, [us, start]), (1 : F)) ∈ events) :
    Arrays.readLevels traces us = levelRange start.val (Arrays.readLevels traces us).length := by
  induction rank : us.val using Nat.strong_induction_on generalizing us with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request batch inventory (by decide : 48 ≠ 2) sent
    simp only [levelMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [levelNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have view := Arrays.view (b := .level) batch arrays (live.record (bus := 6) (start := 15) (width := 6) (by decide))
      rw [Nested.Levels.readLevels_nil view (live.poly (e := c 16) (by decide))]
      rfl
    · simp only [levelSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have view := Arrays.view (b := .level) batch arrays (live.record (bus := 6) (start := 28) (width := 6) (by decide))
      have size : (Arrays.readLevels traces (cell r.cur 28)).length = (cell r.cur 32).val := by
        simpa [Arrays.readLevels] using view.length
      have bound : (cell r.cur 32).val < 2 ^ 28 := view.bound
      obtain ⟨lt, shape⟩ := Nested.Levels.readLevels_snoc view (live.column (rhs := k 1) (by decide))
      have prior : cell r.cur 30 = cell r.cur 12 := live.column (rhs := c 12) (by decide)
      have entry : cell r.cur 31 = cell r.cur 21 := live.column (rhs := c 21) (by decide)
      rw [prior] at lt
      rw [prior, entry] at shape
      have older := ih _ (rank ▸ lt) (live.request (bus := 48) (message := [c 12, c 18]) (by decide)) rfl
      simp only [total] at older
      have last := (LevelMax.record batch level
        (live.record (bus := 4) (start := 21) (width := 7) (by decide))).shape.isParam
        (live.column (rhs := k 1) (by decide))
      have index : cell r.cur 23 = (-1 + cell r.cur 18) + cell r.cur 32 :=
        live.column (rhs := (k (-1) +ₑ c 18) +ₑ c 32) (by decide)
      have startB := live.natBound (col := 18) (by decide)
      have count := size
      rw [shape, List.length_append, List.length_singleton] at count
      have val : (cell r.cur 23).val = (Arrays.readLevels traces (cell r.cur 12)).length + (cell r.cur 18).val := by
        have sum : cell r.cur 23 + 1 = cell r.cur 18 + cell r.cur 32 := by grind
        have vals := congrArg Fin.val sum
        rw [Fin.val_add, Fin.val_add] at vals
        have inside := (cell r.cur 23).isLt
        change ((cell r.cur 23).val + 1) % 2013265921 = _ at vals
        omega
      change Levels.read traces (cell r.cur 21) = .param (cell r.cur 23).val at last
      rw [shape, List.length_append, List.length_singleton, last, val, levelRange, List.range_succ, List.map_append,
        List.map_singleton]
      congr 1

/-- The three level arrays: the levels of the recursor, those of the block
in the recursor's numbering, and those of the block itself. -/
structure HeaderLevels (traces : List (Option Trace)) (r : Frame) : Prop where
  identity : Arrays.readLevels traces (cell r.cur 90) = levelRange 0 (cell r.cur 136).val
  shifted : Arrays.readLevels traces (cell r.cur 189) = levelRange (cell r.cur 102).val (cell r.cur 136).val
  recursor : Arrays.readLevels traces (cell r.cur 170) =
    levelRange 0 ((cell r.cur 136).val + (cell r.cur 102).val)

theorem header_levels (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (level : K.Levels.checkAir key = true) (inventory : checkLevelParams key = true)
    (h : Header.Row key params pvs traces events hdr j r) : HeaderLevels traces r := by
  have live := (genHdr_row store.batch checked h).active
  have facts := genHdr_facts store checked take concat h
  have read {us start : F} := levelParams_of_request (us := us) (start := start) store.batch store.arrays level inventory
  have id_ := read (live.request (bus := 48) (message := [c 90, k 0]) (by decide))
  have sh := read (live.request (bus := 48) (message := [c 189, c 102]) (by decide))
  have rec_ := read (live.request (bus := 48) (message := [c 170, k 0]) (by decide))
  simp only [total, facts.idLevels_length, facts.shLevels_length, facts.recLevels_length] at id_ sh rec_
  exact ⟨id_, sh, by rw [rec_, Nat.add_comm]; rfl⟩

end VLean.K.Nested.HeaderRest
