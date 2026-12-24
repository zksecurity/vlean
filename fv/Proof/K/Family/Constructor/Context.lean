import Proof.K.Family.Constructor.Inventory
import Proof.K.Family.Recursive.Target

/-! The context of a constructor row. Its request on bus 70 is answered by the
`adm-family` row of one member, which fixes the member at the row's position,
its motive, the type and recursor constants at the block's levels, the index
count and the elimination flag.

The row also provides `FamilyTarget`, the reading of which the recursive field
fold needs. `readsTarget` proves it from two facts about recorded messages.
`Recursive.AdmitsMembers` cannot serve here. It speaks about every assignment
of the columns that satisfies the listed part of the row, and that part leaves
the index array free: any recorded array can take its place, so the premise
would force one length on all of them. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)
open Family.Recursive (Keyed ReadsTarget levels_length target)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {b : Block}

/-- The slot record of a member's recursor has the recursor's universe count. -/
def CountsUniverses (d : Decoders) (events : List Event) (b : Block) : Prop :=
  ∀ {id kind arity : F} {rest : List F}, ((7, id :: kind :: arity :: rest), (1 : F)) ∈ events →
    ∀ m ∈ b.members, d.slot id = m.recursor.index → arity.val = b.numUniverses + b.large.toNat

/-- The `FamilyTarget` messages of a family key have the members' index counts. -/
def CountsIndices (events : List Event) (b : Block) (block recs ps levels pre motives : F) : Prop :=
  ∀ {t head motive applied nidx : F},
    ((74, [block, recs, ps, levels, pre, motives, t, head, motive, applied, nidx]), (1 : F)) ∈
      events →
    ∀ m, b.members[t.val]? = some m → nidx.val = m.numIndices

/-- The member that a context describes. -/
structure Describes (d : Decoders) (traces : List (Option Trace)) (b : Block) (m : Member)
    (motives i ind motive rec large nidx : F) : Prop where
  member : b.members[i.val]? = some m
  motive : (Arrays.readArray d traces motives)[i.val]? = some (readExpr d traces motive)
  former : readExpr d traces ind = recursiveFamily b m
  recursor : readExpr d traces rec = recursorHead b m
  large : large = Nested.Occur.bit b.large
  indices : nidx.val = m.numIndices

/-- The provider of the context has the fields of the `FamilyTarget` provider. -/
theorem target_of_context (live : Active params events memberRow r) :
    Active params events target r :=
  ⟨live.live, live.zero, live.send, live.bound⟩

theorem describes_of_row (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (get : Arrays.checkGet key = true)
    (levelAir : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (live : Active params events target r)
    (keyed : Keyed d traces b (cell r.cur 22) (cell r.cur 296) (cell r.cur 348))
    (counted : CountsUniverses d events b)
    (indices : ∀ m, b.members[(cell r.cur 89).val]? = some m →
      (cell r.cur 114).val = m.numIndices) :
    ∃ m, Describes d traces b m (cell r.cur 202) (cell r.cur 89) (cell r.cur 92) (cell r.cur 166)
      (cell r.cur 287) (cell r.cur 124) (cell r.cur 114) := by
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
  -- the level arrays of the two constants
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
  have slotCount : (cell r.cur 235).val = b.numUniverses + b.large.toNat :=
    counted (live.record (bus := 7) (start := 233) (width := 24) (by decide)) member
      (List.mem_of_getElem? memberAt) recursorAt.1.symm
  have count : (cell r.cur 316).val = b.numUniverses + b.large.toNat := by
    have eq := live.column (col := 316) (rhs := c 235) (by decide)
    simp only [total] at eq
    rw [eq, slotCount]
  have large : cell r.cur 124 = Nested.Occur.bit b.large := by
    have flag := live.poly (e := c 124 *ₑ (k (-1) +ₑ c 124)) (by decide)
    have sum := live.column (col := 235) (rhs := c 31 +ₑ c 124) (by decide)
    have eq := live.column (col := 352) (rhs := c 31) (by decide)
    simp only [total] at flag sum eq
    have bound : (cell r.cur 31).val < 2 ^ 28 := eq ▸ shiftedBound
    rw [sum, Fin.val_add, arity] at slotCount
    rw [arity] at bound
    rcases (babyBear_mul_eq_zero _ _).mp flag with zero | one
    · rw [zero] at slotCount ⊢
      change (b.numUniverses + 0) % 2013265921 = _ at slotCount
      cases large : b.large
      · rfl
      · rw [large] at slotCount
        change _ = _ + 1 at slotCount
        omega
    · have one : cell r.cur 124 = 1 := by grind
      rw [one] at slotCount ⊢
      change (b.numUniverses + 1) % 2013265921 = _ at slotCount
      cases large : b.large
      · rw [large] at slotCount
        change _ = _ + 0 at slotCount
        omega
      · rfl
  have all : d.readLevels (cell r.cur 312) = universes (b.numUniverses + b.large.toNat) 0 := by
    have range := Nested.HeaderRest.levelParams_of_request store.batch store.arrays levelAir
      levelParams (live.request (bus := 48) (message := [c 312, k 0]) (by decide))
    simp only [total] at range
    rw [reader, range, allLen, count]
    simp [Nested.HeaderRest.levelRange, universes]
  have head := const_read store (live.expr (start := 92) (by decide))
    (live.column (col := 93) (rhs := k 3) (by decide))
  rw [live.column (col := 94) (rhs := c 29) (by decide),
    live.column (col := 95) (rhs := c 348) (by decide)] at head
  have recHead := const_read store (live.expr (start := 287) (by decide))
    (live.column (col := 288) (rhs := k 3) (by decide))
  rw [live.column (col := 289) (rhs := c 233) (by decide),
    live.column (col := 290) (rhs := c 312) (by decide)] at recHead
  simp only [total] at head recHead motiveAt
  refine ⟨member, memberAt, motiveAt, ?_, ?_, large, indices member memberAt⟩
  · rw [head, keyed.levels, recursiveFamily, same.1]
  · rw [recHead, all, recursorHead, recursorAt.1]

/-- The meaning of a `FamilyTarget` request with the given family key. -/
theorem readsTarget (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : Recursive.checkInventory key = true) (get : Arrays.checkGet key = true)
    (quotient : Judgment.Quotient.checkApps key = true) (levelAir : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    {block recs ps levels pre motives : F} (keyed : Keyed d traces b block recs levels)
    (counted : CountsUniverses d events b)
    (indices : CountsIndices events b block recs ps levels pre motives) :
    ReadsTarget d traces events b block recs ps levels pre motives := by
  intro t head motive applied nidx sent
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
    (Recursive.checkInventory_bus checked (bus := 74) (members := Recursive.targetMembers)
      (by simp [Recursive.rules])) (by decide) sent
  simp only [Recursive.targetMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [target, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨m, described⟩ := describes_of_row store reader get levelAir levelParams live keyed counted
    (indices sent)
  have apps := Judgment.Quotient.readsApps store quotient
    (live.request (bus := 61) (message := [c 287, c 226, c 269]) (by decide))
  simp only [total] at apps
  exact ⟨m, described.member, described.motive, described.former,
    by rw [apps, described.recursor]; rfl, described.indices⟩

/-- The context request of a constructor row describes a member of the block. -/
theorem describes_of_context (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (levelAir : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (live : Active params events ctorRow r)
    (keyed : Keyed d traces b (cell r.cur 31) (cell r.cur 338) (cell r.cur 409))
    (counted : CountsUniverses d events b)
    (indices : ∀ m, b.members[(cell r.cur 148).val]? = some m →
      (cell r.cur 266).val = m.numIndices) :
    ∃ m, Describes d traces b m (cell r.cur 259) (cell r.cur 148) (cell r.cur 151) (cell r.cur 250)
      (cell r.cur 329) (cell r.cur 206) (cell r.cur 266) := by
  obtain ⟨m, among, q, provider, payload⟩ := provider_of_request store.batch
    (checkInventory_context checked) (by decide)
    (live.request (bus := 70) (message := contextMessage) (by decide))
  rw [List.mem_singleton] at among
  subst among
  simp only [memberRow, contextMessage, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at payload
  obtain ⟨block, recs, ps, levels, pre, motives, _, _, i, _, _, _, _, ind, motive, _, recursor, _,
    large, _, _, _, nidx, _⟩ := payload
  rw [← block, ← recs, ← levels] at keyed
  rw [← i, ← nidx] at indices
  rw [← motives, ← i, ← ind, ← motive, ← recursor, ← large, ← nidx]
  exact describes_of_row store reader get levelAir levelParams (target_of_context provider) keyed
    counted indices

end VLean.K.Family.Constructor
