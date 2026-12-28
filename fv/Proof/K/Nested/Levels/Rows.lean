import Proof.K.Nested.Levels.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl Expressions LevelMax
open LevelNorm (eq need array)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Live.column {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    {col : Nat} {rhs : Swirl.Expr} (mem : eq m.selector col rhs ∈ m.zeros) :
    cell r.cur col = total params r rhs :=
  eq_of_sub (live.gated (poly := .sub (c col) rhs) mem)

theorem Live.need {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    {bus : Nat} {message : List Swirl.Expr} (mem : need m.selector bus message ∈ m.requests) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events :=
  live.request (count := c m.selector) mem live.selected

/-- The decoded level array named by a selected row's record request. -/
theorem Live.arrayView {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    {start : Nat} (mem : array m.selector start ∈ m.requests) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start + 1))
      (cell r.cur (start + 2)) (cell r.cur (start + 3)) (cell r.cur (start + 4)) :=
  Arrays.view (b := .level) batch arrays
    (Live.need live (bus := 6) (message := (List.range' start 6).map c) mem)

theorem readLevels_nil {id tag prior entry len : F}
    (view : Arrays.View .level traces id tag prior entry len) (nil : tag = 0) :
    Arrays.readLevels traces id = [] := by
  rcases view.cases with ⟨_, shape⟩ | ⟨snoc, _, _⟩
  · simp [Arrays.readLevels, shape]
  · exact absurd (nil.symm.trans snoc) (by decide)

theorem readLevels_snoc {id tag prior entry len : F}
    (view : Arrays.View .level traces id tag prior entry len) (snoc : tag = 1) :
    prior.val < id.val ∧
      Arrays.readLevels traces id =
        Arrays.readLevels traces prior ++ [VLean.K.Levels.read traces entry] := by
  rcases view.cases with ⟨nil, _⟩ | ⟨_, before, shape⟩
  · exact absurd (nil.symm.trans snoc) (by decide)
  · exact ⟨before, by simp [Arrays.readLevels, shape]⟩

theorem Live.arrayNil {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    {start : Nat} (record : array m.selector start ∈ m.requests)
    (constraint : nilConstraint m.selector start ∈ m.zeros) :
    Arrays.readLevels traces (cell r.cur start) = [] :=
  readLevels_nil (Live.arrayView live batch arrays record)
    (live.gated (poly := c (start + 1)) constraint)

theorem Live.arraySnoc {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    {start prior entry : Nat} (record : array m.selector start ∈ m.requests)
    (constraints : ∀ poly ∈ snocConstraints m.selector start prior entry, poly ∈ m.zeros) :
    (cell r.cur prior).val < (cell r.cur start).val ∧
      Arrays.readLevels traces (cell r.cur start) = Arrays.readLevels traces (cell r.cur prior) ++
        [VLean.K.Levels.read traces (cell r.cur entry)] := by
  have tag := Live.column live (col := start + 1) (rhs := k 1)
    (constraints _ (by simp [snocConstraints]))
  have pre := Live.column live (col := start + 2) (rhs := c prior)
    (constraints _ (by simp [snocConstraints]))
  have last := Live.column live (col := start + 3) (rhs := c entry)
    (constraints _ (by simp [snocConstraints]))
  simpa only [total, pre, last] using
    readLevels_snoc (Live.arrayView live batch arrays record) tag

end VLean.K.Nested.Levels
