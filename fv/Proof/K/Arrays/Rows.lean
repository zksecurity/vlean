import Proof.K.Arrays.Inventory

/-! Array identifiers name rows in the batch. A snoc reads an earlier
array, so reading its elements never needs a bound on the depth supplied
by the prover. -/

set_option autoImplicit false
namespace VLean.K.Arrays
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {b : Kind} {id : F} {trace : Trace} {j : Nat} {fields : List F} {r : Frame}

def Kind.HasRow (b : Kind) (traces : List (Option Trace)) (id : F) (a : Array F) : Prop :=
  ∃ trace j fields, ReadAt traces b.store trace j id fields ∧ a = (frameAt trace #[] j).cur

noncomputable def Kind.rowAt (b : Kind) (traces : List (Option Trace)) (id : F) : Array F := by
  classical
  exact if h : ∃ a, b.HasRow traces id a then Classical.choose h else #[]

noncomputable def Kind.read (b : Kind) (traces : List (Option Trace)) (id : F) : List F :=
  let a := b.rowAt traces id
  if cell a 7 = 1 ∧ (cell a 8).val < id.val then b.read traces (cell a 8) ++ [cell a 9]
  else []
termination_by id.val
decreasing_by exact (by assumption : cell a 7 = 1 ∧ (cell a 8).val < id.val).2

theorem rowAt_eq (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces b.store trace j id fields) :
    b.rowAt traces id = (frameAt trace #[] j).cur := by
  have ex : ∃ a, b.HasRow traces id a := ⟨_, trace, j, fields, found, rfl⟩
  rw [Kind.rowAt, dite_eq_left ex]
  obtain ⟨trace', j', _, chosen, eq⟩ := Classical.choose_spec ex
  obtain ⟨_, rfl, rfl, _⟩ :=
    found.unique batch.stores batch.evaluation batch.bounds rfl chosen
  exact eq

theorem lookup (batch : Batch key params pvs heights traces events)
    (sent : ((b.store.bus, id :: fields), (1 : F)) ∈ events) :
    ∃ trace j, ReadAt traces b.store trace j id fields := by
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  obtain ⟨s, trace, j, bus, found⟩ :=
    lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance onlyBus
      (by cases b <;> decide : b.store.bus ∈ storeBuses) sent
  have same : s = b.store := by cases b <;> cases s <;> simp [Kind.store, Store.bus] at bus ⊢
  exact ⟨trace, j, same ▸ found⟩

theorem index_eq (found : ReadAt traces b.store trace j id fields) :
    id = cell (frameAt trace #[] j).cur 1 := by cases b <;> exact found.indexEq

theorem id_bound (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces b.store trace j id fields) : id.val < 2 ^ 28 := by
  rw [index_eq found]
  exact found.sequence_bound batch.stores batch.evaluation batch.bounds

theorem gate_eq (h : Checked events b.reqs r) : cell r.cur b.gate = cell r.cur 7 := by
  have eq := h.zeroAt (poly := c 0 *ₑ c 7 -ₑ c b.gate) (by simp [Kind.reqs, Kind.common])
  simp only [total, h.live, Fin.one_mul] at eq
  grind

theorem tag_bit (h : Checked events b.reqs r) : cell r.cur 7 = 0 ∨ cell r.cur 7 = 1 := by
  have z := h.gatedZero (gate := c 0) (poly := c 7 *ₑ (k (-1) +ₑ c 7))
    (by simp [Kind.reqs, Kind.common]) h.live
  simp only [total] at z
  have eq : (-1 : F) + cell r.cur 7 = cell r.cur 7 - 1 := by grind
  exact babyBear_bit _ (by rwa [eq] at z)

theorem nil_gate (h : Checked events b.reqs r) (off : cell r.cur 7 = 0) :
    total #[] r b.nilGate = 1 := by
  simp only [Kind.nilGate, total, h.live, gate_eq h, off, Fin.zero_mul, Fin.add_zero]

theorem length_bound (h : Checked events b.reqs r) : (cell r.cur 10).val < 2 ^ 28 :=
  h.splitAt (gate := c 0) (value := c 10) (lo := b.gate + 1) (hi := b.gate + 2)
    (by simp [Kind.reqs, Kind.common]) h.live

theorem length_eq (h : Checked events b.reqs r) (on : cell r.cur 7 = 1) :
    cell r.cur 10 = 1 + cell r.cur (b.gate + 8) :=
  h.equalAt (gate := b.gate) (rhs := k 1 +ₑ c (b.gate + 8))
    (by simp [Kind.reqs, Kind.common]) ((gate_eq h).trans on)

def Kind.prefixFields (b : Kind) (r : Frame) :=
  (List.range' (b.gate + 5) b.store.payload.2).map (cell r.cur)

theorem prefix_request (h : Checked events b.reqs r) (on : cell r.cur 7 = 1) :
    ((b.store.bus, cell r.cur 8 :: b.prefixFields r), (1 : F)) ∈ events :=
  h.requestAt (gate := c b.gate) (cols := 8 :: List.range' (b.gate + 5) b.store.payload.2)
    (by simp [Kind.reqs, Kind.common]) ((gate_eq h).trans on)

theorem prefix_lt (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces b.store trace j id fields)
    (h : Checked events b.reqs (frameAt trace #[] j))
    (on : cell (frameAt trace #[] j).cur 7 = 1) :
    (cell (frameAt trace #[] j).cur 8).val < id.val := by
  obtain ⟨_, _, prev⟩ := lookup batch (prefix_request h on)
  have diff := h.splitAt (gate := c b.gate) (value := difference) (lo := b.gate + 3)
    (hi := b.gate + 4) (by simp [Kind.reqs, Kind.common]) ((gate_eq h).trans on)
  exact (Range.lt28 (id_bound batch prev) (id_bound batch found) diff
    (by rw [index_eq found]; simp only [difference, total]; grind)).1

theorem read_nil (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces b.store trace j id fields)
    (off : cell (frameAt trace #[] j).cur 7 = 0) : b.read traces id = [] := by
  rw [Kind.read, rowAt_eq batch found]
  simp [off]

theorem read_snoc (batch : Batch key params pvs heights traces events)
    (found : ReadAt traces b.store trace j id fields)
    (h : Checked events b.reqs (frameAt trace #[] j))
    (on : cell (frameAt trace #[] j).cur 7 = 1) :
    b.read traces id = b.read traces (cell (frameAt trace #[] j).cur 8) ++
      [cell (frameAt trace #[] j).cur 9] := by
  rw [Kind.read, rowAt_eq batch found]
  exact ite_eq_left ⟨on, prefix_lt batch found h on⟩

/-- Shared metadata and constructor equations of the two array stores.
The nil record permits arbitrary unused prefix and entry fields. -/
structure View (b : Kind) (traces : List (Option Trace)) (id snoc prior entry len : F) : Prop where
  length : (b.read traces id).length = len.val
  bound : len.val < 2 ^ 28
  cases : (snoc = 0 ∧ b.read traces id = []) ∨
    (snoc = 1 ∧ prior.val < id.val ∧ b.read traces id = b.read traces prior ++ [entry])

private theorem payload (found : ReadAt traces b.store trace j id fields)
    {snoc prior entry len : F} {tail : List F}
    (shape : fields = snoc :: prior :: entry :: len :: tail) :
    snoc = cell (frameAt trace #[] j).cur 7 ∧ prior = cell (frameAt trace #[] j).cur 8 ∧
    entry = cell (frameAt trace #[] j).cur 9 ∧ len = cell (frameAt trace #[] j).cur 10 := by
  have eq := shape.symm.trans found.fieldsEq
  cases b <;> simp only [Kind.store, Store.fields, Store.payload, L.cols, List.range',
    List.map_cons, List.map_nil, List.cons.injEq] at eq <;> exact ⟨eq.1, eq.2.1, eq.2.2.1, eq.2.2.2.1⟩

private theorem prefix_shape (b : Kind) (r : Frame) :
    ∃ tail, b.prefixFields r = cell r.cur (b.gate + 5) :: cell r.cur (b.gate + 6) ::
      cell r.cur (b.gate + 7) :: cell r.cur (b.gate + 8) :: tail := by
  cases b <;> exact ⟨_, rfl⟩

theorem view (batch : Batch key params pvs heights traces events) (inv : checkInventory key = true)
    {snoc prior entry len : F} {tail : List F}
    (sent : ((b.store.bus, id :: snoc :: prior :: entry :: len :: tail), (1 : F)) ∈ events) :
    View b traces id snoc prior entry len := by
  induction rank : id.val using Nat.strong_induction_on generalizing id snoc prior entry len tail with
  | ind _ ih =>
    obtain ⟨trace, j, found⟩ := lookup batch sent
    have h := checked batch inv found
    obtain ⟨s, p, e, l⟩ := payload found rfl
    rw [s, p, e, l]
    rcases tag_bit h with off | on
    · have nil := read_nil batch found off
      have z : cell (frameAt trace #[] j).cur 10 = 0 :=
        h.gatedZero (gate := b.nilGate) (poly := c 10) (by simp [Kind.reqs, Kind.common]) (nil_gate h off)
      exact ⟨by rw [nil, z]; rfl, length_bound h, .inl ⟨off, nil⟩⟩
    · have lt := prefix_lt batch found h on
      have prev := prefix_request h on
      obtain ⟨_, shape⟩ := prefix_shape b (frameAt trace #[] j)
      rw [shape] at prev
      have v := ih _ (rank ▸ lt) prev rfl
      have eq := read_snoc batch found h on
      refine ⟨?_, length_bound h, .inr ⟨on, lt, eq⟩⟩
      rw [eq, List.length_append, v.length, length_eq h on, valAddOne v.bound]
      rfl

end VLean.K.Arrays
