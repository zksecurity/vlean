import Proof.K.Family.Recursive.Heads
import Proof.K.Family.Recursive.Closing
import Proof.CoreSoundness.Substitution

/-! The member that a recursive field targets. The admission row of a member
(AIR 212) provides `FamilyTarget` on bus 74: the member's former at the
block's levels, its motive, its recursor applied to the shared prefix, and
its index count. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {b : Block}

/-- The arrays of the family key describe the block: the former and recursor
slots of the members in order, and the block's level instance. -/
structure Keyed (d : Decoders) (traces : List (Option Trace)) (b : Block) (block recs levels : F) :
    Prop where
  formers : SameHeads (Arrays.readArray d traces block) (blockHeads b)
  recursors : SameHeads (Arrays.readArray d traces recs) (b.members.map (recursorHead b))
  levels : d.readLevels levels = universes b.numUniverses b.large.toNat

/-- The meaning of a `FamilyTarget` request with the given family key. -/
def ReadsTarget (d : Decoders) (traces : List (Option Trace)) (events : List Event) (b : Block)
    (block recs ps levels pre motives : F) : Prop :=
  ∀ {t head motive applied nidx : F},
    ((74, [block, recs, ps, levels, pre, motives, t, head, motive, applied, nidx]), (1 : F)) ∈
      events →
    ∃ target, b.members[t.val]? = some target ∧
      (Arrays.readArray d traces motives)[t.val]? = some (readExpr d traces motive) ∧
      readExpr d traces head = recursiveFamily b target ∧
      readExpr d traces applied = apps (recursorHead b target) (Arrays.readArray d traces pre) ∧
      nidx.val = target.numIndices

/-- What the admission row of a member must agree on with the block, beyond
its `FamilyTarget` record: the elimination flag and the index count. Both
are parts of the statement that the row admits that member of the block. -/
def AdmitsMembers (params : Array F) (events : List Event) (b : Block)
    (block recs ps levels pre motives : F) : Prop :=
  ∀ {r : Frame}, Active params events target r →
    [cell r.cur 22, cell r.cur 296, cell r.cur 219, cell r.cur 348, cell r.cur 226,
      cell r.cur 202] =
      [block, recs, ps, levels, pre, motives] →
    cell r.cur 124 = Nested.Occur.bit b.large ∧
      ∀ m, b.members[(cell r.cur 89).val]? = some m → (cell r.cur 114).val = m.numIndices

theorem levels_length (h : Active params events target r)
    (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {start : Nat}
    (mem : LevelNorm.array 0 start ∈ target.reads) :
    (Arrays.readLevels traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have view := Arrays.view (b := .level) batch arrays (h.record (bus := 6) (width := 6) mem)
  exact ⟨by simpa [Arrays.readLevels] using view.length, view.bound⟩

theorem readsTarget (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (quotient : Judgment.Quotient.checkApps key = true) (levelAir : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    {block recs ps levels pre motives : F} (keyed : Keyed d traces b block recs levels)
    (admits : AdmitsMembers params events b block recs ps levels pre motives) :
    ReadsTarget d traces events b block recs ps levels pre motives := by
  intro t head motive applied nidx sent
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
    (checkInventory_bus checked (bus := 74) (members := targetMembers) (by simp [rules]))
    (by decide) sent
  simp only [targetMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [target, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨large, indices⟩ := admits live rfl
  -- the former at the member's position
  have formerAt := Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 22, c 89, c 101]) (by decide)) (readExpr d traces)
  have former := const_read store (live.expr (start := 101) (by decide))
    (live.column (col := 102) (rhs := k 3) (by decide))
  rw [live.column (col := 103) (rhs := c 29) (by decide)] at former
  simp only [total] at formerAt former
  rw [former] at formerAt
  obtain ⟨us, formerAt⟩ := keyed.formers.get formerAt
  have formerAt := CoreSoundness.lookupExpr formerAt
  rw [blockHeads, List.getElem?_map, Option.map_eq_some_iff] at formerAt
  obtain ⟨member, memberAt, same⟩ := formerAt
  simp only [recursiveFamily, VLean.Expr.const.injEq] at same
  -- its recursor
  have recursorAt := Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 296, c 89, c 303]) (by decide)) (readExpr d traces)
  have recursor := const_read store (live.expr (start := 303) (by decide))
    (live.column (col := 304) (rhs := k 3) (by decide))
  rw [live.column (col := 305) (rhs := c 233) (by decide)] at recursor
  simp only [total] at recursorAt recursor
  rw [recursor] at recursorAt
  obtain ⟨vs, recursorAt⟩ := keyed.recursors.get recursorAt
  have recursorAt := CoreSoundness.lookupExpr recursorAt
  rw [List.getElem?_map, memberAt, Option.map_some, Option.some.injEq] at recursorAt
  simp only [recursorHead, VLean.Expr.const.injEq] at recursorAt
  have motiveAt := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 202, c 89, c 166]) (by decide)) (readExpr d traces))
  -- the level instances
  have blockLevels := keyed.levels
  rw [reader] at blockLevels
  obtain ⟨shiftedLen, shiftedBound⟩ := levels_length live store.batch store.arrays (start := 348)
    (by decide)
  obtain ⟨allLen, _⟩ := levels_length live store.batch store.arrays (start := 312) (by decide)
  have arity : (cell r.cur 31).val = b.numUniverses := by
    have eq := live.column (col := 352) (rhs := c 31) (by decide)
    simp only [total] at eq
    rw [← eq, ← shiftedLen, blockLevels]
    simp [universes]
  have count : (cell r.cur 316).val = b.numUniverses + b.large.toNat := by
    have eq := live.column (col := 316) (rhs := c 235) (by decide)
    have sum := live.column (col := 235) (rhs := c 31 +ₑ c 124) (by decide)
    have eq' := live.column (col := 352) (rhs := c 31) (by decide)
    simp only [total] at eq sum eq'
    have bound : (cell r.cur 31).val < 2 ^ 28 := eq' ▸ shiftedBound
    rw [eq, sum, large, Fin.val_add, arity]
    rw [arity] at bound
    cases b.large
    · change (b.numUniverses + 0) % 2013265921 = _ + 0
      omega
    · change (b.numUniverses + 1) % 2013265921 = _ + 1
      omega
  have all : d.readLevels (cell r.cur 312) = universes (b.numUniverses + b.large.toNat) 0 := by
    have range := Nested.HeaderRest.levelParams_of_request store.batch store.arrays levelAir
      levelParams
      (live.request (bus := 48) (message := [c 312, k 0]) (by decide))
    simp only [total] at range
    rw [reader, range, allLen, count]
    simp [Nested.HeaderRest.levelRange, universes]
  -- the two applied heads
  have head := const_read store (live.expr (start := 92) (by decide))
    (live.column (col := 93) (rhs := k 3) (by decide))
  rw [live.column (col := 94) (rhs := c 29) (by decide),
    live.column (col := 95) (rhs := c 348) (by decide)] at head
  have recHead := const_read store (live.expr (start := 287) (by decide))
    (live.column (col := 288) (rhs := k 3) (by decide))
  rw [live.column (col := 289) (rhs := c 233) (by decide),
    live.column (col := 290) (rhs := c 312) (by decide)] at recHead
  have applied := Judgment.Quotient.readsApps store quotient
    (live.request (bus := 61) (message := [c 287, c 226, c 269]) (by decide))
  simp only [total] at head recHead applied motiveAt
  refine ⟨member, memberAt, motiveAt, ?_, ?_, indices member memberAt⟩
  · rw [head, keyed.levels, recursiveFamily, same.1]
  · rw [applied, recHead, all, recursorHead, recursorAt.1]
    rfl

end VLean.K.Family.Recursive
