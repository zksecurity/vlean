import Proof.K.Arrays.Levels
import Proof.K.Structural

/-! Lookup by natural index in the two array stores. Both rules remove
the last element. The split in the recursive case proves that the index
is strictly before this element. -/

set_option autoImplicit false
namespace VLean.K.Arrays
open Swirl Stores Expressions Structural
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

def Kind.bus : Kind → Nat
  | .expr => 8
  | .level => 9

def Kind.indexCol : Kind → Nat
  | .expr => 17
  | .level => 14

def Kind.output : Kind → Nat
  | .expr => 8
  | .level => 7

def Kind.start : Kind → Nat
  | .expr => 88
  | .level => 90

def Kind.diffLo : Kind → Nat
  | .expr => 36
  | .level => 30

def Kind.getCommon (b : Kind) : List Requirement :=
  [.request b.store.bus (List.range' 1 (1 + b.store.payload.2)) (c 0),
   .split (c 0) (c b.indexCol) (b.indexCol + 1) (b.indexCol + 2),
   equalWhen 0 2 (k 1)]

def Kind.last (b : Kind) : Rule :=
  ⟨b.start, (match b with | .expr => 27 | .level => 23), [1, b.indexCol, b.output],
    b.getCommon ++ [equalWhen 0 4 (c b.output), equalWhen 0 5 (k 1 +ₑ c b.indexCol)]⟩

def Kind.diff (b : Kind) : Swirl.Expr := k (-2) +ₑ c 5 +ₑ c b.indexCol *ₑ k (-1)

def Kind.prev (b : Kind) : Rule :=
  ⟨b.start + 1, b.diffLo + 2, [1, b.indexCol, b.output],
    b.getCommon ++ [equalWhen 0 3 (c (b.indexCol + 3)),
      .split (c 0) b.diff b.diffLo (b.diffLo + 1),
      .request b.bus [b.indexCol + 3, b.indexCol, b.output] (c 0)]⟩

def checkGet (key : OracleCircuit) : Bool :=
  [Kind.expr, .level].all fun b => checkBus key b.bus [b.last, b.prev]

inductive Indexed : List F → Nat → F → Prop
  | last (p : List F) (x : F) (i : Nat) (len : (p ++ [x]).length = i + 1) :
      Indexed (p ++ [x]) i x
  | prev (p : List F) (x tail : F) (i : Nat) (before : i + 1 < (p ++ [tail]).length)
      (entry : Indexed p i x) : Indexed (p ++ [tail]) i x

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {b : Kind} {r : Frame} {id i x : F}

private theorem lookup_view (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true)
    {extra : List Requirement} (h : Checked events (b.getCommon ++ extra) r) :
    let a := cell r.cur
    (a 3).val < (a 1).val ∧ b.read traces (a 1) = b.read traces (a 3) ++ [a 4] ∧
    (b.read traces (a 1)).length = (a 5).val ∧ (a 5).val < 2 ^ 28 ∧
    (a b.indexCol).val < 2 ^ 28 := by
  have sent := h.requestAt (gate := c 0) (bus := b.store.bus)
    (cols := List.range' 1 (1 + b.store.payload.2)) (by simp [Kind.getCommon]) h.live
  have shaped : ∃ tail, ((b.store.bus, cell r.cur 1 :: cell r.cur 2 :: cell r.cur 3 ::
      cell r.cur 4 :: cell r.cur 5 :: tail), (1 : F)) ∈ events := by
    cases b <;> exact ⟨_, sent⟩
  obtain ⟨_, request⟩ := shaped
  have v := view batch inv request
  have on : cell r.cur 2 = 1 :=
    h.equalAt (gate := 0) (rhs := k 1) (by simp [Kind.getCommon]) h.live
  have bound := h.splitAt (gate := c 0) (value := c b.indexCol)
    (lo := b.indexCol + 1) (hi := b.indexCol + 2) (by simp [Kind.getCommon]) h.live
  rcases v.cases with ⟨off, _⟩ | ⟨_, lt, step⟩
  · rw [on] at off; contradiction
  · exact ⟨lt, step, v.length, v.bound, bound⟩

private theorem index_before {idx count diff : F}
    (small : idx.val < 2 ^ 28) (split : diff.val < 2 ^ 28)
    (eq : diff = count - idx - 2) : idx.val + 1 < count.val := by
  have balance : idx + 1 + 1 + diff = count := by grind
  have vals := congrArg Fin.val balance
  rw [Fin.val_add, Fin.val_add, Fin.val_add] at vals
  change (((idx.val + 1) % 2013265921 + 1) % 2013265921 + diff.val) % 2013265921 = count.val at vals
  omega

theorem indexed (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (check : checkGet key = true)
    (sent : ((b.bus, [id, i, x]), (1 : F)) ∈ events) :
    Indexed (b.read traces id) i.val x := by
  have audited := List.all_eq_true.mp check b (by cases b <;> decide)
  induction rank : id.val using Nat.strong_induction_on generalizing id with
  | ind _ ih =>
    obtain ⟨rule, mem, r, h, fields⟩ := receive batch (by cases b <;> decide) audited sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · change [id, i, x] = [cell r.cur 1, cell r.cur b.indexCol, cell r.cur b.output] at fields
      simp only [List.cons.injEq, and_true] at fields
      obtain ⟨_, step, len, _, small⟩ := lookup_view (b := b) batch inv h
      have value : cell r.cur 4 = cell r.cur b.output := h.equalAt (gate := 0)
        (rhs := c b.output) (by simp [Kind.last]) h.live
      have size : cell r.cur 5 = 1 + cell r.cur b.indexCol := h.equalAt (gate := 0)
        (rhs := k 1 +ₑ c b.indexCol) (by simp [Kind.last]) h.live
      rw [fields.1, fields.2.1, fields.2.2, step, value]
      exact .last _ _ _ (by rw [← value, ← step, len, size, valAddOne small])
    · change [id, i, x] = [cell r.cur 1, cell r.cur b.indexCol, cell r.cur b.output] at fields
      simp only [List.cons.injEq, and_true] at fields
      obtain ⟨lt, step, len, _, small⟩ := lookup_view (b := b) batch inv h
      have child : cell r.cur 3 = cell r.cur (b.indexCol + 3) := h.equalAt (gate := 0)
        (rhs := c (b.indexCol + 3)) (by simp [Kind.prev]) h.live
      have request := h.requestAt (gate := c 0) (bus := b.bus)
        (cols := [b.indexCol + 3, b.indexCol, b.output]) (by simp [Kind.prev]) h.live
      have split := h.splitAt (gate := c 0) (value := b.diff) (lo := b.diffLo)
        (hi := b.diffLo + 1) (by simp [Kind.prev]) h.live
      have before := index_before (count := cell r.cur 5) small split (by simp only [Kind.diff, total]; grind)
      have recReq : ((b.bus, [cell r.cur 3, i, x]), (1 : F)) ∈ events := by
        rw [child, fields.2.1, fields.2.2]
        exact request
      have prev := ih _ (by rw [← rank, fields.1]; exact lt) recReq rfl
      rw [fields.1, step]
      exact .prev _ _ _ _ (by rw [← step, len, fields.2.1]; exact before) prev

theorem get (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (check : checkGet key = true)
    (sent : ((8, [id, i, x]), (1 : F)) ∈ events) (read : F → VLean.Expr) :
    Core.Get ((Kind.expr.read traces id).map read) i.val (read x) := by
  have h := indexed (b := .expr) batch inv check sent
  clear sent
  generalize Kind.expr.read traces id = arr at *
  generalize i.val = n at *
  induction h with
  | last p x i len =>
    rw [List.map_append, List.map_singleton]
    exact .get_last _ _ _ (by simpa using len)
  | prev p x tail i before _ ih =>
    rw [List.map_append, List.map_singleton]
    exact .get_prev _ _ _ _ (by simpa using before) ih

theorem lget (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (check : checkGet key = true)
    (sent : ((9, [id, i, x]), (1 : F)) ∈ events) :
    Core.LGet (readLevels traces id) i.val (Levels.read traces x) := by
  have h := indexed (b := .level) batch inv check sent
  unfold readLevels
  clear sent
  generalize Kind.level.read traces id = arr at *
  generalize i.val = n at *
  induction h with
  | last p x i len =>
    rw [List.map_append, List.map_singleton]
    exact .lget_last _ _ _ (by simpa using len)
  | prev p x tail i before _ ih =>
    rw [List.map_append, List.map_singleton]
    exact .lget_prev _ _ _ _ (by simpa using before) ih

end VLean.K.Arrays
