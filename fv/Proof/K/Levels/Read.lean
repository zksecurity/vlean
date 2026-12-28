import Proof.K.Levels.Node
import Spec.Rules.LevelConstruction

/-! The level denoted by each index of the level store. The decoder follows
the stored kind and descends to children only at strictly smaller indices, so
it is total. On the live rows of a checked evaluation it agrees with the
record: constructor, lpb, zero flag and positive flag. -/

set_option autoImplicit false
namespace VLean.K.Levels
open Swirl Stores

/-- Decode the row at an index. An unused index, an unknown kind and a child
that is not strictly below all decode to zero. None of them occurs at a live
row of a checked evaluation. -/
def decode (rows : F → Option (Array F)) (id : F) : Level :=
  match rows id with
  | none => .zero
  | some row =>
    if cell row 7 = 0 then .zero
    else if cell row 7 = 1 then .param (cell row 8).val
    else if cell row 7 = 2 then
      if _ : (cell row 8).val < id.val then .succ (decode rows (cell row 8)) else .zero
    else if cell row 7 = 3 then
      if _ : (cell row 8).val < id.val ∧ (cell row 9).val < id.val then
        .max (decode rows (cell row 8)) (decode rows (cell row 9))
      else .zero
    else if cell row 7 = 4 then
      if _ : (cell row 8).val < id.val ∧ (cell row 9).val < id.val then
        .imax (decode rows (cell row 8)) (decode rows (cell row 9))
      else .zero
    else .zero
termination_by id.val

theorem decode_zero {rows : F → Option (Array F)} {id : F} {row : Array F}
    (stored : rows id = some row) (kind : cell row 7 = 0) : decode rows id = .zero := by
  rw [decode]
  simp only [stored]
  rw [ite_eq_left kind]

theorem decode_param {rows : F → Option (Array F)} {id : F} {row : Array F}
    (stored : rows id = some row) (kind : cell row 7 = 1) :
    decode rows id = .param (cell row 8).val := by
  rw [decode]
  simp only [stored]
  rw [ite_eq_right (by rw [kind]; decide), ite_eq_left kind]

theorem decode_succ {rows : F → Option (Array F)} {id : F} {row : Array F}
    (stored : rows id = some row) (kind : cell row 7 = 2)
    (before : (cell row 8).val < id.val) :
    decode rows id = .succ (decode rows (cell row 8)) := by
  rw [decode]
  simp only [stored]
  rw [ite_eq_right (by rw [kind]; decide), ite_eq_right (by rw [kind]; decide),
    ite_eq_left kind, dite_eq_left before]

theorem decode_max {rows : F → Option (Array F)} {id : F} {row : Array F}
    (stored : rows id = some row) (kind : cell row 7 = 3)
    (leftBefore : (cell row 8).val < id.val) (rightBefore : (cell row 9).val < id.val) :
    decode rows id = .max (decode rows (cell row 8)) (decode rows (cell row 9)) := by
  rw [decode]
  simp only [stored]
  rw [ite_eq_right (by rw [kind]; decide), ite_eq_right (by rw [kind]; decide),
    ite_eq_right (by rw [kind]; decide), ite_eq_left kind,
    dite_eq_left ⟨leftBefore, rightBefore⟩]

theorem decode_imax {rows : F → Option (Array F)} {id : F} {row : Array F}
    (stored : rows id = some row) (kind : cell row 7 = 4)
    (leftBefore : (cell row 8).val < id.val) (rightBefore : (cell row 9).val < id.val) :
    decode rows id = .imax (decode rows (cell row 8)) (decode rows (cell row 9)) := by
  rw [decode]
  simp only [stored]
  rw [ite_eq_right (by rw [kind]; decide), ite_eq_right (by rw [kind]; decide),
    ite_eq_right (by rw [kind]; decide), ite_eq_right (by rw [kind]; decide), ite_eq_left kind,
    dite_eq_left ⟨leftBefore, rightBefore⟩]

/-- The index of a live row of the level store. -/
def Stored (traces : List (Option Trace)) (id : F) : Prop :=
  ∃ (trace : Trace) (j : Nat) (fields : List F), ReadAt traces .level trace j id fields

theorem Flagged.stored {traces : List (Option Trace)} {id lpb zero positive : F}
    (h : Flagged traces id lpb zero positive) : Stored traces id := by
  obtain ⟨trace, j, fields, found, _⟩ := h
  exact ⟨trace, j, fields, found⟩

/-- The kind of the record `row` at index `id` and the level it builds from
its children, which are live rows at strictly smaller indices. Column 7 is
the kind, and columns 8 and 9 are the two operands. -/
inductive Constructor (traces : List (Option Trace)) (read : F → Level) (id : F)
    (row : Array F) : Prop
  | zero (kind : cell row 7 = 0) (level : read id = .zero)
  | param (kind : cell row 7 = 1) (level : read id = .param (cell row 8).val)
  | succ (kind : cell row 7 = 2) (child : Stored traces (cell row 8))
      (before : (cell row 8).val < id.val) (level : read id = .succ (read (cell row 8)))
  | max (kind : cell row 7 = 3) (left : Stored traces (cell row 8))
      (right : Stored traces (cell row 9)) (leftBefore : (cell row 8).val < id.val)
      (rightBefore : (cell row 9).val < id.val)
      (level : read id = .max (read (cell row 8)) (read (cell row 9)))
  | imax (kind : cell row 7 = 4) (left : Stored traces (cell row 8))
      (right : Stored traces (cell row 9)) (leftBefore : (cell row 8).val < id.val)
      (rightBefore : (cell row 9).val < id.val)
      (level : read id = .imax (read (cell row 8)) (read (cell row 9)))

/-- The record `row` at index `id` denotes `read id`. Columns 10, 11 and 12
are its lpb, zero flag and positive flag. -/
structure Denotes (traces : List (Option Trace)) (read : F → Level) (id : F)
    (row : Array F) : Prop where
  constructor : Constructor traces read id row
  lpb : (cell row 10).val = Core.lpb (read id)
  isZero : cell row 11 = if (read id).isZero then 1 else 0
  positive : cell row 12 = if Core.positive (read id) then 1 else 0

/-- One function reads every live row of the level store of the batch. -/
def Interprets (traces : List (Option Trace)) (read : F → Level) : Prop :=
  ∀ (trace : Trace) (j : Nat) (id : F) (fields : List F),
    ReadAt traces .level trace j id fields → Denotes traces read id (frameAt trace #[] j).cur

/-- A record whose zero flag is set denotes a level that is zero for every
universe assignment. -/
theorem Denotes.isZero_of_flag {traces : List (Option Trace)} {read : F → Level} {id : F}
    {row : Array F} (h : Denotes traces read id row) (flag : cell row 11 = 1) :
    (read id).isZero = true := by
  have eq := h.isZero
  rw [flag] at eq
  cases value : (read id).isZero with
  | true => rfl
  | false =>
    rw [value] at eq
    exact absurd eq (by decide)

/-- Two readings of one store agree at every stored index. -/
theorem Interprets.agree {traces : List (Option Trace)} {read other : F → Level}
    (h : Interprets traces read) (h' : Interprets traces other) {id : F}
    (stored : Stored traces id) : read id = other id := by
  have bounded : ∀ (n : Nat) (id : F), id.val < n → Stored traces id → read id = other id := by
    intro n
    induction n with
    | zero => intro _ lt; exact absurd lt (Nat.not_lt_zero _)
    | succ n ih =>
      intro id lt ⟨trace, j, fields, found⟩
      have child {x : F} (before : x.val < id.val) (stored : Stored traces x) :
          read x = other x := ih x (by omega) stored
      rcases (h trace j id fields found).constructor with
        ⟨kind, level⟩ | ⟨kind, level⟩ | ⟨kind, operand, before, level⟩ |
        ⟨kind, left, right, leftBefore, rightBefore, level⟩ |
        ⟨kind, left, right, leftBefore, rightBefore, level⟩ <;>
      rcases (h' trace j id fields found).constructor with
        ⟨kind', level'⟩ | ⟨kind', level'⟩ | ⟨kind', _, _, level'⟩ |
        ⟨kind', _, _, _, _, level'⟩ | ⟨kind', _, _, _, _, level'⟩ <;>
      first
        | exact absurd (kind.symm.trans kind') (by decide)
        | rw [level, level', child leftBefore left, child rightBefore right]
        | rw [level, level', child before operand]
        | rw [level, level']
  exact bounded (id.val + 1) id (Nat.lt_succ_self _) stored

private theorem and_flag (a b : Bool) :
    (if a then (1 : F) else 0) * (if b then 1 else 0) = if (a && b) then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem or_flag (a b : Bool) :
    (if a then (1 : F) else 0) + (if b then 1 else 0) -
      (if a then 1 else 0) * (if b then 1 else 0) = if (a || b) then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem succ_val {x : F} (bound : x.val < 2 ^ 28) : (1 + x).val = x.val + 1 := by
  rw [Fin.val_add]
  change (1 + x.val) % 2013265921 = x.val + 1
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- When each live row is located by its index and has the shape of `Node`,
the decoder reads the whole store. The flags follow by induction on the index. -/
theorem interprets_of_nodes {traces : List (Option Trace)} {rows : F → Option (Array F)}
    (located : ∀ (trace : Trace) (j : Nat) (id : F) (fields : List F),
      ReadAt traces .level trace j id fields → rows id = some (frameAt trace #[] j).cur)
    (nodes : ∀ (trace : Trace) (j : Nat) (id : F) (fields : List F),
      ReadAt traces .level trace j id fields → Node traces (frameAt trace #[] j).cur) :
    Interprets traces (decode rows) := by
  have bounded : ∀ (n : Nat) (trace : Trace) (j : Nat) (id : F) (fields : List F),
      id.val < n → ReadAt traces .level trace j id fields →
      Denotes traces (decode rows) id (frameAt trace #[] j).cur := by
    intro n
    induction n with
    | zero => intro _ _ _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | succ n ih =>
      intro trace j id fields lt found
      have stored := located trace j id fields found
      have index : id = cell (frameAt trace #[] j).cur 1 := found.indexEq
      have child {x lpb zero positive : F} (flagged : Flagged traces x lpb zero positive)
          (before : x.val < id.val) :
          lpb.val = Core.lpb (decode rows x) ∧
          zero = (if (decode rows x).isZero then 1 else 0) ∧
          positive = (if Core.positive (decode rows x) then 1 else 0) := by
        obtain ⟨trace', i, fields', found', rfl, rfl, rfl⟩ := flagged
        have denoted := ih trace' i x fields' (by omega) found'
        exact ⟨denoted.lpb, denoted.isZero, denoted.positive⟩
      rcases nodes trace j id fields found with
        ⟨kind, _, _, lpb, isZero, positive⟩ | ⟨kind, _, bound, lpb, isZero, positive⟩ |
        ⟨kind, _, before, flagged, isZero, positive⟩ |
        ⟨kind, leftBefore, rightBefore, left, right, lpb, isZero, positive⟩ |
        ⟨kind, leftBefore, rightBefore, left, right, lpb, isZero, positive⟩
      · have level := decode_zero stored kind
        refine ⟨.zero kind level, ?_, ?_, ?_⟩
        · rw [level, lpb]; rfl
        · rw [level, isZero]; rfl
        · rw [level, positive]; rfl
      · have level := decode_param stored kind
        refine ⟨.param kind level, ?_, ?_, ?_⟩
        · rw [level, lpb, succ_val bound]; rfl
        · rw [level, isZero]; rfl
        · rw [level, positive]; rfl
      · rw [← index] at before
        have level := decode_succ stored kind before
        obtain ⟨childLpb, _, _⟩ := child flagged before
        refine ⟨.succ kind flagged.stored before level, ?_, ?_, ?_⟩
        · rw [level, childLpb]; rfl
        · rw [level, isZero]; rfl
        · rw [level, positive]; rfl
      · rw [← index] at leftBefore rightBefore
        have level := decode_max stored kind leftBefore rightBefore
        obtain ⟨leftLpb, leftZero, leftPositive⟩ := child left leftBefore
        obtain ⟨rightLpb, rightZero, rightPositive⟩ := child right rightBefore
        refine ⟨.max kind left.stored right.stored leftBefore rightBefore level, ?_, ?_, ?_⟩
        · rw [level, lpb, leftLpb, rightLpb]; rfl
        · rw [level, isZero, leftZero, rightZero, and_flag]; rfl
        · rw [level, positive, leftPositive, rightPositive, or_flag]; rfl
      · rw [← index] at leftBefore rightBefore
        have level := decode_imax stored kind leftBefore rightBefore
        obtain ⟨leftLpb, _, _⟩ := child left leftBefore
        obtain ⟨rightLpb, rightZero, rightPositive⟩ := child right rightBefore
        refine ⟨.imax kind left.stored right.stored leftBefore rightBefore level, ?_, ?_, ?_⟩
        · rw [level, lpb, leftLpb, rightLpb]; rfl
        · rw [level, isZero, rightZero]; rfl
        · rw [level, positive, rightPositive]; rfl
  intro trace j id fields found
  exact bounded (id.val + 1) trace j id fields (Nat.lt_succ_self _) found

open Classical in
/-- The row stored at an index of the level store, when the index is in use. -/
noncomputable def rowAt (traces : List (Option Trace)) (id : F) : Option (Array F) :=
  if h : Stored traces id then some (frameAt h.choose #[] h.choose_spec.choose).cur else none

/-- The level read at each index of the level store of a batch. -/
noncomputable def read (traces : List (Option Trace)) : F → Level := decode (rowAt traces)

end VLean.K.Levels
