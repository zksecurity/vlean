import Proof.K.Family.Member.Close
import Proof.K.Family.Tele
import Proof.K.Family.Direct.Helpers
import Proof.K.Nested.HeaderRest.Levels
import Proof.K.Judgment.Grouped.Apps
import Proof.K.Judgment.Iota.Premises

/-! What one selected row of `adm-family` reads: the block's constant for the
member, its universe array, the opened variables, the motive, the major
premise and the ranks of its checks. The structures `ReadsBlockData` and
`ReadsMemberData` say which block and member the row describes. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl Core Core.Families
open Expressions hiding childDifference
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active childDifference previous const_read)
open Judgment.Stuck (ReadsConcat array_nil array_snoc)
open Tele (gated gatedSplit gatedEq no optional gated_request gated_eq optional_of_live no_eq_one)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- The interpretation of the stores and helper buses that the row requests. -/
structure Support (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  tele : Tele.Support key params pvs heights traces events d
  telescope : Tele.checkTelescope key = true
  level : d.readLevel = Levels.read traces
  levels : d.readLevels = Arrays.readLevels traces
  levelRows : Levels.checkAir key = true
  concat : ReadsConcat d traces events
  apps : Judgment.Grouped.ReadsApps d traces events
  shift : Judgment.Iota.ReadsLInst d traces events
  norm : ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events → LNorm (d.readLevel u) (d.readLevel n)
  consecutive : ∀ {us start : F}, ((48, [us, start]), (1 : F)) ∈ events →
    d.readLevels us = universes (d.readLevels us).length start.val
  locals : ∀ {xs bound : F}, ((64, [xs, bound]), (1 : F)) ∈ events →
    LocalsAfter (Arrays.readArray d traces xs) bound.val
  close : ∀ {e xs out : F}, ((62, [e, xs, out]), (1 : F)) ∈ events →
    ClosePi Abs (readExpr d traces e) (Arrays.readArray d traces xs) (readExpr d traces out)

/-- The block `b` whose shared columns the row carries: its array of types,
its universe array, its parameters and its elimination flag. -/
structure ReadsBlockData (d : Decoders) (traces : List (Option Trace)) (r : Frame) (b : Block) :
    Prop where
  members : Tele.ReadsBlock d traces (cell r.cur 22) b
  numUniverses : b.numUniverses = (d.readLevels (cell r.cur 348)).length
  numParams : b.numParams = (Arrays.readArray d traces (cell r.cur 219)).length
  large : b.large = decide (cell r.cur 124 = 1)

/-- The member `m` of the block that the row admits. -/
structure ReadsMemberData (d : Decoders) (traces : List (Option Trace)) (r : Frame) (b : Block)
    (m : Families.Member) : Prop where
  position : b.members[(cell r.cur 89).val]? = some m
  numIndices : m.numIndices = (Arrays.readArray d traces (cell r.cur 110)).length
  formerType : m.former.type = readExpr d traces (cell r.cur 32)
  recursorType : m.recursor.type = readExpr d traces (cell r.cur 236)
  isK : m.isK = decide (cell r.cur 86 = 1)

section Row

variable (sup : Support key params pvs heights traces events d) (live : Active params events member r)
include live

omit live in
theorem bit_val {x : F} (bit : x = 0 ∨ x = 1) : x.val = (decide (x = 1)).toNat := by
  rcases bit with rfl | rfl <;> decide

theorem large_bit : cell r.cur 124 = 0 ∨ cell r.cur 124 = 1 :=
  Tele.bit_of_live live (bit := 124) (by decide)

include sup

/-! ### Constants and universes -/

/-- The universe array of the row holds the parameters of the block, after
one more if the recursor eliminates into every sort. -/
theorem universes_read {b : Block} (block : ReadsBlockData d traces r b) :
    d.readLevels (cell r.cur 348) = universes b.numUniverses b.large.toNat := by
  have h := sup.consecutive (live.request (bus := 48) (message := [c 348, c 124]) (by decide))
  simp only [total] at h
  rw [h, bit_val (large_bit live), ← block.numUniverses, ← block.large]

/-- The slot of the row is the slot of the member. -/
theorem former_index {b : Block} {m : Families.Member} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) : m.former.index = d.slot (cell r.cur 29) := by
  have store := sup.tele.store
  have get := Tele.getElem?_of_get (Arrays.get store.batch store.arrays sup.tele.gets
    (live.request (bus := 8) (message := [c 22, c 89, c 101]) (by decide)) (readExpr d traces))
  have entry := const_read store (live.expr (start := 101) (by decide))
    (live.column (rhs := k 3) (by decide))
  have slot : cell r.cur 103 = cell r.cur 29 := live.column (rhs := c 29) (by decide)
  change (Arrays.readArray d traces (cell r.cur 22))[(cell r.cur 89).val]? =
    some (readExpr d traces (cell r.cur 101)) at get
  rw [block.members, List.getElem?_map, own.position, entry] at get
  simp only [Option.map_some, Option.some.injEq, VLean.Expr.const.injEq, Nat.reduceAdd] at get
  rw [get.1, slot]

/-- The type constant of the row, at the universe array of the block. -/
theorem family_read {b : Block} {m : Families.Member} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) :
    readExpr d traces (cell r.cur 92) = recursiveFamily b m := by
  have read := const_read sup.tele.store (live.expr (start := 92) (by decide))
    (live.column (rhs := k 3) (by decide))
  have slot : cell r.cur 94 = cell r.cur 29 := live.column (rhs := c 29) (by decide)
  have us : cell r.cur 95 = cell r.cur 348 := live.column (rhs := c 348) (by decide)
  simp only [Nat.reduceAdd, slot, us, universes_read sup live block] at read
  rw [read, recursiveFamily, former_index sup live block own]

/-! ### Local variables -/

/-- The variables of the opened type are the parameters and the indices. -/
theorem variables_read : Arrays.readArray d traces (cell r.cur 79) =
    Arrays.readArray d traces (cell r.cur 219) ++ Arrays.readArray d traces (cell r.cur 110) :=
  sup.concat (live.request (bus := 60) (message := [c 219, c 110, c 79]) (by decide))

theorem motive_read : readExpr d traces (cell r.cur 166) =
    .fvar (cell r.cur 168).val (readExpr d traces (cell r.cur 193)) := by
  have read := fvar_read sup.tele.store live (start := 166) (by decide)
    (live.column (rhs := k 1) (by decide))
  have type : cell r.cur 169 = cell r.cur 193 := live.column (rhs := c 193) (by decide)
  simpa only [Nat.reduceAdd, type] using read

/-- The motive is the entry of the shared motives at the member's position. -/
theorem motive_at : (Arrays.readArray d traces (cell r.cur 202))[(cell r.cur 89).val]? =
    some (readExpr d traces (cell r.cur 166)) :=
  Tele.getElem?_of_get (Arrays.get sup.tele.store.batch sup.tele.store.arrays sup.tele.gets
    (live.request (bus := 8) (message := [c 202, c 89, c 166]) (by decide)) (readExpr d traces))

theorem major_read : readExpr d traces (cell r.cur 127) =
    .fvar (cell r.cur 129).val (readExpr d traces (cell r.cur 150)) := by
  have read := fvar_read sup.tele.store live (start := 127) (by decide)
    (live.column (rhs := k 1) (by decide))
  have type : cell r.cur 130 = cell r.cur 150 := live.column (rhs := c 150) (by decide)
  simpa only [Nat.reduceAdd, type] using read

/-- The type of the major premise is the member at the parameters and the indices. -/
theorem major_type {b : Block} {m : Families.Member} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) : readExpr d traces (cell r.cur 150) =
      apps (recursiveFamily b m) (Arrays.readArray d traces (cell r.cur 219) ++
        Arrays.readArray d traces (cell r.cur 110)) := by
  have h := sup.apps (live.request (bus := 61) (message := [c 92, c 79, c 150]) (by decide))
  simp only [total] at h
  rw [h, family_read sup live block own, variables_read sup live]
  rfl

/-- The bound of an array's variables, from its record. -/
theorem array_fvb {start : Nat} (mem : Nested.Apps.arrayRecord 0 start ∈ member.reads) :
    arrayFvb (Arrays.readArray d traces (cell r.cur start)) = (cell r.cur (start + 6)).val ∧
      (cell r.cur (start + 6)).val < 2 ^ 28 := by
  have store := sup.tele.store
  have sent : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
      cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]), (1 : F)) ∈ events :=
    live.record (bus := 5) (start := start) (width := 7) mem
  have attributes := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    sent).2.2.1
  exact ⟨attributes.fvb_eq, attributes.fvb_lt⟩

/-- A stored sort. -/
theorem sort_read {start : Nat} (mem : Nested.Apps.exprRecord 0 start ∈ member.reads)
    (tag : cell r.cur (start + 1) = 2) : readExpr d traces (cell r.cur start) =
      .sort (d.readLevel (cell r.cur (start + 2))) := by
  have sent := (live.expr (start := start) mem).fields
  rw [tag] at sent
  exact Tele.sort_of_request sup.tele.store sent

/-! ### Ranks -/

/-- The former's telescope is opened no later than `ready`. -/
theorem telescope_ready : (cell r.cur 393).val ≤ (cell r.cur 257).val :=
  le28 (Tele.telescope_rank sup.tele sup.telescope (live.request (bus := 76)
      (message := [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393]) (by decide)))
    (live.bound (s := ⟨c 0, c 257 +ₑ c 393 *ₑ k (-1), 402, 403⟩) (by decide) live.live)
    (by simp only [total]; grind)

end Row

end VLean.K.Family.Member
