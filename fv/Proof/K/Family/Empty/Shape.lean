import Proof.K.Family.Empty.Rows
import Proof.K.Nested.HeaderRest.Levels
import Proof.K.Judgment.Batch
import Proof.K.Slot.Closure
import Spec.Rules.Families.Direct

/-! The block that an empty-family row denotes, and its two types. The
former's type is a sort. The recursor's type is fixed by the records of
its motive and its result, up to the level array of the former's universe
parameters, which the `LevelParams` request determines. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl Core Core.Families Expressions
open Judgment.Normal (Active)
open Judgment.Application (Store)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The former read at slot 8 and the recursor read at slot 35. The names
are those that `name` gives to the two name digests of the slots. -/
noncomputable def member (d : Decoders) (traces : List (Option Trace)) (name : J0.Digest → ConLeche.Name)
    (r : Frame) : Member where
  former := ⟨d.slot (cell r.cur 8), name (Point.digest r 16), readExpr d traces (cell r.cur 11)⟩
  numIndices := 0
  ctors := []
  recursor := ⟨d.slot (cell r.cur 35), name (Point.digest r 43), readExpr d traces (cell r.cur 38)⟩
  isK := false

/-- The block of one inductive type without parameters, indices or constructors. -/
noncomputable def block (d : Decoders) (traces : List (Option Trace)) (name : J0.Digest → ConLeche.Name)
    (r : Frame) : Block where
  numUniverses := (cell r.cur 10).val
  numParams := 0
  members := [member d traces name r]
  recursive := false
  large := true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {d : Decoders} {name : J0.Digest → ConLeche.Name}

/-- The former and the recursor are the entries of the block. -/
theorem entries_eq : (block d traces name r).entries =
    [⟨(member d traces name r).former, .former 0, (cell r.cur 10).val⟩,
      ⟨(member d traces name r).recursor, .recursor 0, (cell r.cur 10).val + 1⟩] := rfl

/-- The former's type is a literal sort. -/
theorem former_sort (store : Store key params pvs heights traces events d)
    (h : Active params events rule r) :
    readExpr d traces (cell r.cur 11) = .sort (d.readLevel (cell r.cur 74)) := by
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 11) (start := 73) (width := 8) (by decide))
  have kind : cell r.cur 73 = 2 := h.column (rhs := k 2) (by decide)
  simpa [construct, tag, x, kind] using eq

/-- The checked type of the recursor's type is a literal sort. -/
theorem recursor_sort (store : Store key params pvs heights traces events d)
    (h : Active params events rule r) :
    readExpr d traces (cell r.cur 59) = .sort (d.readLevel (cell r.cur 61)) := by
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (h.record (bus := 3) (start := 59) (width := 9) (by decide))
  have kind : cell r.cur 60 = 2 := h.column (rhs := k 2) (by decide)
  simpa [construct, tag, x, kind] using eq

/-- The major premise applies the former to its universe parameters, which
the recursor numbers from one. -/
theorem major_read (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : d.readLevels = Arrays.readLevels traces) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events rule r) :
    readExpr d traces (cell r.cur 90) = directMajor (block d traces name r) (member d traces name r) ∧
      (cell r.cur 10).val < 2 ^ 28 := by
  obtain ⟨row, eq, tag, x, y⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 90) (start := 97) (width := 8) (by decide))
  have kind : cell r.cur 97 = 3 := h.column (rhs := k 3) (by decide)
  have slot : cell r.cur 98 = cell r.cur 8 := h.column (rhs := c 8) (by decide)
  have view := Arrays.view (b := .level) batch store.arrays
    (record_sent h (bus := 6) (id := 99) (start := 105) (width := 5) (by decide))
  have length : cell r.cur 108 = cell r.cur 10 := h.column (rhs := c 10) (by decide)
  have size : (Arrays.readLevels traces (cell r.cur 99)).length = (cell r.cur 108).val := by
    simpa [Arrays.readLevels] using view.length
  have range := Nested.HeaderRest.levelParams_of_request batch store.arrays level levelParams
    (h.request (bus := 48) (message := [c 99, k 1]) (by decide))
  simp only [total] at range
  rw [size, length] at range
  refine ⟨?_, length ▸ view.bound⟩
  have read : readExpr d traces (cell r.cur 90) =
      .const (d.slot (cell r.cur 98)) (d.readLevels (cell r.cur 99)) := by
    simpa [construct, tag, x, y, kind] using eq
  rw [read, slot, arrays, range]
  simp [directMajor, block, member, universes, Nested.HeaderRest.levelRange, Nat.add_comm]

/-- The motive maps the major premise to the sort of the first parameter. -/
theorem motive_sort (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (levels : d.readLevel = Levels.read traces) (level : Levels.checkAir key = true)
    (h : Active params events rule r) :
    readExpr d traces (cell r.cur 91) = .sort (.param 0) := by
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 91) (start := 110) (width := 8) (by decide))
  have kind : cell r.cur 110 = 2 := h.column (rhs := k 2) (by decide)
  have param := (LevelMax.record batch level
    (record_sent h (bus := 4) (id := 111) (start := 118) (width := 6) (by decide))).shape.isParam
    (h.column (rhs := k 1) (by decide))
  have zero : cell r.cur 119 = 0 := h.poly (e := c 119) (by decide)
  have read : readExpr d traces (cell r.cur 91) = .sort (d.readLevel (cell r.cur 111)) := by
    simpa [construct, tag, x, kind] using eq
  change Levels.read traces (cell r.cur 111) = .param (cell r.cur 119).val at param
  rw [read, levels, param, zero]
  rfl

/-- The recursor's type is the direct shape without minor premises. -/
theorem recursor_shape (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (levels : d.readLevel = Levels.read traces) (arrays : d.readLevels = Arrays.readLevels traces)
    (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events rule r) :
    readExpr d traces (cell r.cur 38) =
      .pi (directMotive (block d traces name r) (member d traces name r))
        (directResult (block d traces name r) (member d traces name r)) := by
  have major := (major_read (name := name) batch store arrays level levelParams h).1
  have sort := motive_sort batch store levels level h
  have type := store.pi (record_sent h (bus := 3) (id := 38) (start := 81) (width := 8) (by decide))
    (h.column (rhs := k 6) (by decide))
  have motive := store.pi (record_sent h (bus := 3) (id := 82) (start := 89) (width := 8) (by decide))
    (h.column (rhs := k 6) (by decide))
  have result := store.pi (record_sent h (bus := 3) (id := 83) (start := 135) (width := 8) (by decide))
    (h.column (rhs := k 6) (by decide))
  have body := store.app (record_sent h (bus := 3) (id := 137) (start := 143) (width := 8) (by decide))
    (h.column (rhs := k 4) (by decide))
  have same : cell r.cur 136 = cell r.cur 90 := h.column (rhs := c 90) (by decide)
  obtain ⟨fnRow, fn, fnTag, fnIndex, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 144) (start := 151) (width := 8) (by decide))
  obtain ⟨argRow, arg, argTag, argIndex, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 145) (start := 159) (width := 8) (by decide))
  have fnKind : cell r.cur 151 = 0 := h.poly (e := c 151) (by decide)
  have fnVar : cell r.cur 152 = 1 := h.column (rhs := k 1) (by decide)
  have argKind : cell r.cur 159 = 0 := h.poly (e := c 159) (by decide)
  have argVar : cell r.cur 160 = 0 := h.poly (e := c 160) (by decide)
  have fnRead : readExpr d traces (cell r.cur 144) = .bvar 1 := by
    simpa [construct, fnTag, fnIndex, fnKind, fnVar] using fn
  have argRead : readExpr d traces (cell r.cur 145) = .bvar 0 := by
    simpa [construct, argTag, argIndex, argKind, argVar] using arg
  change readExpr d traces (cell r.cur 38) =
    .pi (readExpr d traces (cell r.cur 82)) (readExpr d traces (cell r.cur 83)) at type
  change readExpr d traces (cell r.cur 82) =
    .pi (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 91)) at motive
  change readExpr d traces (cell r.cur 83) =
    .pi (readExpr d traces (cell r.cur 136)) (readExpr d traces (cell r.cur 137)) at result
  change readExpr d traces (cell r.cur 137) =
    .app (readExpr d traces (cell r.cur 144)) (readExpr d traces (cell r.cur 145)) at body
  rw [type, motive, result, body, same, fnRead, argRead, sort, major]
  rfl

/-- The recursor has one more universe parameter than the former. The
former's count is a 28-bit number, so the sum does not wrap. -/
theorem recursor_arity (h : Active params events rule r) (bound : (cell r.cur 10).val < 2 ^ 28) :
    (cell r.cur 37).val = (cell r.cur 10).val + 1 := by
  rw [(slots_of_active h).arity]
  exact Expressions.valAddOne bound

/-- The slot store closes both types under the universe counts of the entries. -/
theorem types_closed (slots : Slot.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (h : Active params events rule r) (bound : (cell r.cur 10).val < 2 ^ 28) :
    ∀ e ∈ (block d traces name r).entries, Closed e.universes e.constant.type := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have reads := batch.slotReading store.expressions store.agrees
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have req := slots_of_active h
  have former := (Slot.closure_of_lookup layout slots batch.evaluation balance boundary batch.bounds
    (id := cell r.cur 8) (kind := cell r.cur 9) (universes := cell r.cur 10) (type := cell r.cur 11)
    (value := cell r.cur 12) (hasValue := cell r.cur 13) (rest := L.cols r.cur 14 18)
    req.former).1.closed reads rfl
  have recursor := (Slot.closure_of_lookup layout slots batch.evaluation balance boundary batch.bounds
    (id := cell r.cur 35) (kind := cell r.cur 36) (universes := cell r.cur 37) (type := cell r.cur 38)
    (value := cell r.cur 39) (hasValue := cell r.cur 40) (rest := L.cols r.cur 41 18)
    req.recursor).1.closed reads rfl
  rw [recursor_arity h bound] at recursor
  intro e mem
  rw [entries_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact former
  · exact recursor

end VLean.K.Family.Empty
