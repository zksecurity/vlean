import Proof.K.Family.Direct.Rows
import Proof.K.Nested.HeaderRest.Levels
import Proof.K.Levels.Predicates
import Proof.K.Judgment.Normal.Premises
import Proof.K.Judgment.Batch
import Proof.K.Slot.Closure

/-! The block that a direct admission row and its constructors denote, and
the types of the former and the recursor. The former's type is a sort, which
is positive or zero according to the rule. The recursor's type is a pi over
the motive, and the loop fixes the rest up to the result, which the row
reads. The universe arrays are determined by the `LevelParams` requests. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Judgment.Application (Store)
open Judgment.Normal (const_read)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Whether the recursor of the row eliminates into every sort. -/
def isLarge (t : Kind) (r : Frame) : Bool :=
  match t with
  | .positive => true
  | .prop => decide (cell r.cur 104 = 1)

/-- A constructor of the loop. The name is the one that `name` gives to the
name digest of the constructor's slot. -/
noncomputable def constructor (d : Decoders) (traces : List (Option Trace))
    (name : J0.Digest → ConLeche.Name) (x : Record) : Constructor where
  index := d.slot x.id
  name := name x.name
  type := readExpr d traces x.type
  numFields := x.form.numFields
  rhs := readExpr d traces x.rhs

/-- The former read at slot 8, the recursor read at slot 48, and the
constructors `cs`. -/
noncomputable def member (d : Decoders) (traces : List (Option Trace))
    (name : J0.Digest → ConLeche.Name) (t : Kind) (r : Frame) (cs : List Record) : Member where
  former := ⟨d.slot (cell r.cur 8), name (Point.digest r 16), readExpr d traces (cell r.cur 11)⟩
  numIndices := 0
  ctors := cs.map (constructor d traces name)
  recursor := ⟨d.slot (cell r.cur 48), name (Point.digest r 56), readExpr d traces (cell r.cur 51)⟩
  isK := decide ((site t r).hashK = 1)

/-- The block of one inductive type without parameters and indices. -/
noncomputable def block (d : Decoders) (traces : List (Option Trace))
    (name : J0.Digest → ConLeche.Name) (t : Kind) (r : Frame) (cs : List Record) : Block where
  numUniverses := (cell r.cur 10).val
  numParams := 0
  members := [member d traces name t r cs]
  recursive := decide (cell r.cur (204 + t.early) = 1)
  large := isLarge t r

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {t : Kind} {r : Frame} {d : Decoders} {name : J0.Digest → ConLeche.Name} {cs : List Record}

/-- The entries of the block: the former, the constructors in order, and the
recursor. -/
theorem entries_eq : (block d traces name t r cs).entries =
    ⟨(member d traces name t r cs).former, .former 0, (cell r.cur 10).val⟩ ::
      (cs.map (constructor d traces name)).zipIdx.map
        (fun x => ⟨x.1.toConstant, .ctor 0 x.2, (cell r.cur 10).val⟩) ++
      [⟨(member d traces name t r cs).recursor, .recursor 0,
        (cell r.cur 10).val + (isLarge t r).toNat⟩] := by
  simp [Block.entries, Block.formers, Block.constructors, Block.recursors, block, member]

/-- The flag for large elimination in the form in which the row requests it. -/
theorem largeFlag_eq (h : Active params events (rule t) r) :
    total params r t.largeFlag = if isLarge t r then 1 else 0 := by
  cases t with
  | positive => rfl
  | prop =>
    have test := h.test (value := k (-1) +ₑ c 36) (bit := 104) (inverse := 105) (by decide)
    change cell r.cur 104 = _
    by_cases one : cell r.cur 104 = 1
    · simp [isLarge, one]
    · have zero : cell r.cur 104 = 0 := by
        by_cases z : total params r (k (-1) +ₑ c 36) = 0
        · exact (one (test.trans (ite_eq_left z))).elim
        · exact test.trans (ite_eq_right z)
      simp [isLarge, zero]

theorem largeFlag_val (h : Active params events (rule t) r) :
    (total params r t.largeFlag).val = (isLarge t r).toNat := by
  rw [largeFlag_eq h]
  cases isLarge t r <;> rfl

/-- The former's type is a literal sort. -/
theorem former_sort (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r) :
    readExpr d traces (cell r.cur 11) = .sort (d.readLevel (cell r.cur (105 + t.early))) := by
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 11) (start := 104 + t.early) (width := 8) (by cases t <;> decide))
  have kind : cell r.cur (104 + t.early) = 2 := h.column (rhs := k 2) (by cases t <;> decide)
  have column : 104 + t.early + 1 = 105 + t.early := by omega
  simpa [construct, tag, x, kind, column] using eq

/-- The rule decides whether the sort is positive or zero. -/
theorem former_level (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (predicates : Levels.Predicates.checkInventory key = true)
    (h : Active params events (rule t) r) :
    match t with
    | .positive => Pos (Levels.read traces (cell r.cur (105 + t.early)))
    | .prop => Zero (Levels.read traces (cell r.cur (105 + t.early))) := by
  cases t with
  | positive =>
    exact Levels.Predicates.pos_of_request batch level predicates
      (h.request (bus := 17) (message := [c 105]) (by decide))
  | prop =>
    exact Levels.Predicates.zero_of_request batch level predicates
      (h.request (bus := 16) (message := [c 107]) (by decide))

/-- The checked type of the recursor's type is a literal sort. -/
theorem recursor_sort (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r) :
    readExpr d traces (cell r.cur 81) = .sort (d.readLevel (cell r.cur 83)) := by
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (h.record (bus := 3) (start := 81) (width := 9) (by cases t <;> decide))
  have kind : cell r.cur 82 = 2 := h.column (rhs := k 2) (by cases t <;> decide)
  simpa [construct, tag, x, kind] using eq

/-- An array of consecutive universe parameters, from its record and its
`LevelParams` request. -/
private theorem universes_read (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    {us snoc prior entry len extra start : F} {n : F}
    (sent : ((6, [us, snoc, prior, entry, len, extra]), (1 : F)) ∈ events)
    (consecutive : ((48, [us, start]), (1 : F)) ∈ events) (size : len = n) :
    Arrays.readLevels traces us = universes n.val start.val ∧ n.val < 2 ^ 28 := by
  have view := Arrays.view (b := .level) batch arrays sent
  have length : (Arrays.readLevels traces us).length = n.val := by
    simpa [Arrays.readLevels, size] using view.length
  have range := Nested.HeaderRest.levelParams_of_request batch arrays level levelParams consecutive
  rw [length] at range
  exact ⟨by simp [range, universes, Nested.HeaderRest.levelRange, Nat.add_comm], size ▸ view.bound⟩

/-- The universe array of the constructors' result has the former's parameters. -/
theorem levels_read (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events (rule t) r) :
    Arrays.readLevels traces (cell r.cur 42) = universes (cell r.cur 10).val 0 ∧
      (cell r.cur 10).val < 2 ^ 28 :=
  universes_read batch arrays level levelParams (start := 0)
    (h.record (bus := 6) (start := 42) (width := 6) (by cases t <;> decide))
    (h.request (bus := 48) (message := [c 42, k 0]) (by cases t <;> decide))
    (h.column (col := 46) (rhs := c 10) (by cases t <;> decide))

/-- The recursor has the former's universe parameters, after one more if it
eliminates into every sort. The former's count is a 28-bit number, so the
sum does not wrap. -/
theorem recursor_arity (h : Active params events (rule t) r) (bound : (cell r.cur 10).val < 2 ^ 28) :
    (cell r.cur 50).val = (cell r.cur 10).val + (isLarge t r).toNat := by
  have arity := h.column (col := 50) (rhs := t.arity) (by cases t <;> decide)
  have flag := largeFlag_eq h
  rw [arity]
  cases t with
  | positive => exact valAddOne bound
  | prop =>
    change cell r.cur 104 = _ at flag
    simp only [Kind.arity, total, flag]
    cases isLarge .prop r
    · simp
    · rw [show cell r.cur 10 + (if true = true then (1 : F) else 0) = 1 + cell r.cur 10 by
        simp only [ite_true]; grind]
      exact valAddOne bound

/-- The constant that denotes the recursor in the equations. -/
theorem recursor_head (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : d.readLevels = Arrays.readLevels traces) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events (rule t) r) (bound : (cell r.cur 10).val < 2 ^ 28) :
    readExpr d traces (cell r.cur 72) =
      .const (member d traces name t r cs).recursor.index
        (universes ((block d traces name t r cs).numUniverses +
          (block d traces name t r cs).large.toNat) 0) := by
  have read := const_read store (h.expr (start := 72) (by cases t <;> decide))
    (h.column (rhs := k 3) (by cases t <;> decide))
  have slot : cell r.cur 74 = cell r.cur 48 := h.column (rhs := c 48) (by cases t <;> decide)
  have us := (universes_read batch store.arrays level levelParams (start := 0)
    (record_sent h (bus := 6) (id := 75) (start := 166 + t.early) (width := 5)
      (by cases t <;> decide))
    (h.request (bus := 48) (message := [c 75, k 0]) (by cases t <;> decide))
    (n := cell r.cur 50) (by
      have size := h.column (col := 169 + t.early) (rhs := c 50) (by cases t <;> decide)
      cases t <;> exact size)).1
  rw [recursor_arity h bound] at us
  simp only [Nat.reduceAdd, slot, arrays, us] at read
  exact read

/-- The major premise applies the former to its universe parameters, which a
recursor with large elimination numbers from one. -/
theorem major_read (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : d.readLevels = Arrays.readLevels traces) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events (rule t) r) :
    readExpr d traces (cell r.cur (121 + t.early)) =
      directMajor (block d traces name t r cs) (member d traces name t r cs) := by
  obtain ⟨row, eq, tag, x, y⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 121 + t.early) (start := 128 + t.early) (width := 8)
      (by cases t <;> decide))
  have kind : cell r.cur (128 + t.early) = 3 := h.column (rhs := k 3) (by cases t <;> decide)
  have slot : cell r.cur (129 + t.early) = cell r.cur 8 := h.column (rhs := c 8) (by cases t <;> decide)
  have us := (universes_read batch store.arrays level levelParams
    (record_sent h (bus := 6) (id := 130 + t.early) (start := 136 + t.early) (width := 5)
      (by cases t <;> decide))
    (h.request (bus := 48) (message := [c (130 + t.early), t.largeFlag]) (by cases t <;> decide))
    (n := cell r.cur 10) (by
      have size := h.column (col := 139 + t.early) (rhs := c 10) (by cases t <;> decide)
      cases t <;> exact size)).1
  rw [largeFlag_val h] at us
  have read : readExpr d traces (cell r.cur (121 + t.early)) =
      .const (d.slot (cell r.cur (129 + t.early))) (d.readLevels (cell r.cur (130 + t.early))) := by
    rw [kind] at tag
    have x : cell row 10 = cell r.cur (129 + t.early) := by cases t <;> exact x
    have y : cell row 11 = cell r.cur (130 + t.early) := by cases t <;> exact y
    simpa [construct, tag, x, y] using eq
  rw [read, slot, arrays, us]
  rfl

/-- The motive maps the major premise to the first universe parameter, or to
`Prop` without large elimination. -/
theorem motive_read (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (levels : d.readLevel = Levels.read traces) (arrays : d.readLevels = Arrays.readLevels traces)
    (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events (rule t) r) :
    readExpr d traces (cell r.cur (113 + t.early)) =
      directMotive (block d traces name t r cs) (member d traces name t r cs) := by
  have motive := store.pi (record_sent h (bus := 3) (id := 113 + t.early) (start := 120 + t.early)
    (width := 8) (by cases t <;> decide)) (h.column (rhs := k 6) (by cases t <;> decide))
  obtain ⟨row, eq, tag, x, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 122 + t.early) (start := 141 + t.early) (width := 8)
      (by cases t <;> decide))
  have kind : cell r.cur (141 + t.early) = 2 := h.column (rhs := k 2) (by cases t <;> decide)
  have shape := (LevelMax.record batch level
    (record_sent h (bus := 4) (id := 142 + t.early) (start := 149 + t.early) (width := 6)
      (by cases t <;> decide))).shape
  have flag := h.column (col := 149 + t.early) (rhs := t.largeFlag) (by cases t <;> decide)
  rw [largeFlag_eq h] at flag
  have zero : cell r.cur (150 + t.early) = 0 :=
    h.poly (e := c (150 + t.early)) (by cases t <;> decide)
  have sort : readExpr d traces (cell r.cur (122 + t.early)) =
      .sort (d.readLevel (cell r.cur (142 + t.early))) := by
    rw [kind] at tag
    have x : cell row 10 = cell r.cur (142 + t.early) := by cases t <;> exact x
    simpa [construct, tag, x] using eq
  have read : Levels.read traces (cell r.cur (142 + t.early)) =
      if isLarge t r then .param 0 else .zero := by
    cases large : isLarge t r with
    | true =>
      have param := shape.isParam (by rw [flag, large]; rfl)
      have param : Levels.read traces (cell r.cur (142 + t.early)) =
        .param (cell r.cur (150 + t.early)).val := by cases t <;> exact param
      rw [param, zero]
      rfl
    | false =>
      have none := shape.isZero (by rw [flag, large]; rfl)
      exact none
  have both : readExpr d traces (cell r.cur (113 + t.early)) =
      .pi (readExpr d traces (cell r.cur (121 + t.early)))
        (readExpr d traces (cell r.cur (122 + t.early))) := by cases t <;> exact motive
  rw [both, sort, levels, read, major_read (name := name) (cs := cs) batch store arrays level levelParams h]
  rfl

/-- The recursor's type is a pi over the motive. -/
theorem recursor_pi (store : Store key params pvs heights traces events d)
    (h : Active params events (rule t) r) :
    readExpr d traces (cell r.cur 51) = .pi (readExpr d traces (cell r.cur (113 + t.early)))
      (readExpr d traces (cell r.cur (114 + t.early))) := by
  have type := store.pi (record_sent h (bus := 3) (id := 51) (start := 112 + t.early) (width := 8)
    (by cases t <;> decide)) (h.column (rhs := k 6) (by cases t <;> decide))
  cases t <;> exact type

/-- The result applies the motive to the major premise below all constructors. -/
theorem result_read (batch : Batch key params pvs heights traces events)
    (store : Store key params pvs heights traces events d)
    (arrays : d.readLevels = Arrays.readLevels traces) (level : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (h : Active params events (rule t) r)
    (count : (cell r.cur 36).val = cs.length) (small : cs.length < 2 ^ 28) :
    readExpr d traces (cell r.cur (171 + t.early)) =
      directResult (block d traces name t r cs) (member d traces name t r cs) := by
  have major := major_read (name := name) (cs := cs) batch store arrays level levelParams h
  have result := store.pi (h.record (bus := 3) (start := 171 + t.early) (width := 9)
    (by cases t <;> decide)) (h.column (rhs := k 6) (by cases t <;> decide))
  have body := store.app (record_sent h (bus := 3) (id := 174 + t.early) (start := 180 + t.early)
    (width := 8) (by cases t <;> decide)) (h.column (rhs := k 4) (by cases t <;> decide))
  have same : cell r.cur (173 + t.early) = cell r.cur (121 + t.early) :=
    h.column (rhs := c (121 + t.early)) (by cases t <;> decide)
  obtain ⟨fnRow, fn, fnTag, fnIndex, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 181 + t.early) (start := 188 + t.early) (width := 8)
      (by cases t <;> decide))
  obtain ⟨argRow, arg, argTag, argIndex, _⟩ := store.read_ctor
    (record_sent h (bus := 3) (id := 182 + t.early) (start := 196 + t.early) (width := 8)
      (by cases t <;> decide))
  have fnKind : cell r.cur (188 + t.early) = 0 := h.poly (e := c (188 + t.early)) (by cases t <;> decide)
  have fnVar : cell r.cur (189 + t.early) = 1 + cell r.cur 36 :=
    h.column (rhs := k 1 +ₑ c 36) (by cases t <;> decide)
  have argKind : cell r.cur (196 + t.early) = 0 := h.poly (e := c (196 + t.early)) (by cases t <;> decide)
  have argVar : cell r.cur (197 + t.early) = 0 := h.poly (e := c (197 + t.early)) (by cases t <;> decide)
  have fnRead : readExpr d traces (cell r.cur (181 + t.early)) = .bvar (cs.length + 1) := by
    have position : (1 + cell r.cur 36).val = cs.length + 1 := by
      rw [valAddOne (count ▸ small), count]
    rw [fnKind] at fnTag
    have index : cell fnRow 10 = 1 + cell r.cur 36 := by cases t <;> exact fnIndex.trans fnVar
    simpa [construct, fnTag, index, position] using fn
  have argRead : readExpr d traces (cell r.cur (182 + t.early)) = .bvar 0 := by
    rw [argKind] at argTag
    have index : cell argRow 10 = 0 := by cases t <;> exact argIndex.trans argVar
    simpa [construct, argTag, index] using arg
  have pi : readExpr d traces (cell r.cur (171 + t.early)) =
      .pi (readExpr d traces (cell r.cur (173 + t.early)))
        (readExpr d traces (cell r.cur (174 + t.early))) := by cases t <;> exact result
  have app : readExpr d traces (cell r.cur (174 + t.early)) =
      .app (readExpr d traces (cell r.cur (181 + t.early)))
        (readExpr d traces (cell r.cur (182 + t.early))) := by cases t <;> exact body
  rw [pi, app, same, fnRead, argRead, major]
  simp [directResult, member]

end VLean.K.Family.Direct
