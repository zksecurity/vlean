import Proof.K.Family.Seal.Constructors

/-! What the running values of the two chains amount to: the recursive flag
of the block is the disjunction over all constructor rows, the erasable flag
is the conjunction, and a member's first minor premise has as many minor
premises before it as the earlier members have constructors. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member)
open Judgment.Normal (Active record tagTests)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem bit {m : Member} {r : Frame} (h : Active params events m r) {i : Nat}
    (mem : LevelNorm.on m.selector (c i *ₑ (k (-1) +ₑ c i)) ∈ m.zeros) :
    cell r.cur i = 0 ∨ cell r.cur i = 1 := by
  have zero := h.poly mem
  simp only [total] at zero
  exact (babyBear_mul_eq_zero _ _).mp zero |>.imp_right fun h => by grind

private theorem or_one {a b p : F} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hp : b * a = p) :
    a + b + p * (-1) = 1 ↔ b = 1 ∨ a = 1 := by
  subst hp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem and_one {a b : F} (hb : b = 0 ∨ b = 1) : b * a = 1 ↔ b = 1 ∧ a = 1 := by
  rcases hb with rfl | rfl
  · constructor
    · intro h; exact absurd ((Fin.zero_mul a).symm.trans h) (by decide)
    · rintro ⟨h, _⟩; exact absurd h (by decide)
  · rw [Fin.one_mul]; simp

/-! ## The flags of a constructor -/

/-- The constructor is recursive: its field fold on bus 69 has result one. -/
def Recursive (r : Frame) : Prop := cell r.cur 160 = 1
/-- The constructor is erasable: its field check on bus 66 has result one. -/
def Erasable (r : Frame) : Prop := cell r.cur 110 = 1
/-- The constructor has no field. -/
def Nullary (r : Frame) : Prop := cell r.cur 117 = 0

theorem Chain.flags {x y : Progress} {ks : List (Nat × Frame)}
    (h : Chain key params pvs traces events x ks y) (recursive : x.recursive = 0) (erasable : x.erasable = 1)
    (nullary : x.nullary = 1) :
    (y.recursive = 1 ↔ ∃ e ∈ ks, Recursive e.2) ∧ (y.erasable = 1 ↔ ∀ e ∈ ks, Erasable e.2) ∧
      (y.nullary = 1 ↔ ∀ e ∈ ks, Nullary e.2) := by
  induction h with
  | nil => simp [recursive, erasable, nullary]
  | @snoc ks j r before row ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have live := row.active
    have b1 := bit live (i := 160) (by decide)
    have b2 := bit live (i := 478) (by decide)
    have b3 := bit live (i := 479) (by decide)
    have b4 := bit live (i := 480) (by decide)
    have p1 := live.poly (e := c 478 *ₑ c 160 -ₑ c 566) (by decide)
    have p2 := live.poly (e := c 479 *ₑ c 110 -ₑ c 567) (by decide)
    have p3 := live.poly (e := c 480 *ₑ c 564 -ₑ c 568) (by decide)
    have test := live.test (value := c 117) (bit := 564) (inverse := 565) (by decide)
    simp only [total] at p1 p2 p3 test
    simp only [prior] at ih1 ih2 ih3
    have none : cell r.cur 564 = 1 ↔ Nullary r := by
      rw [test, Nullary]
      by_cases z : cell r.cur 117 = 0 <;> simp [z]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, exists_or, or_and_right,
      exists_eq_left, ← ih1, ← ih2, ← ih3]
    refine ⟨?_, ?_, ?_⟩
    · exact or_one b1 b2 (by grind)
    · change cell r.cur 567 = 1 ↔ _
      rw [← show cell r.cur 479 * cell r.cur 110 = cell r.cur 567 by grind]
      exact and_one b3
    · change cell r.cur 568 = 1 ↔ _
      rw [← show cell r.cur 480 * cell r.cur 564 = cell r.cur 568 by grind, ← none]
      exact and_one b4

/-- The flags that a member row reads at the end of its chain. -/
theorem Constructors.flags {r : Frame} {ks : List (Nat × Frame)}
    (h : Constructors key params pvs traces events r ks) :
    (cell r.cur 406 = 1 ↔ ∃ e ∈ ks, Recursive e.2) ∧ (cell r.cur 407 = 1 ↔ ∀ e ∈ ks, Erasable e.2) ∧
      (cell r.cur 408 = 1 ↔ ∀ e ∈ ks, Nullary e.2) :=
  h.chain.flags rfl rfl rfl

theorem Path.flags {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y)
    (recursive : x.recursive = 0) (erasable : x.erasable = 1) :
    (y.recursive = 1 ↔ ∃ e ∈ ms, cell e.2.cur 406 = 1) ∧
      (y.erasable = 1 ↔ ∀ e ∈ ms, cell e.2.cur 407 = 1) := by
  induction h with
  | nil => simp [recursive, erasable]
  | @snoc ms j r prior row ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have live := row.active
    have b1 := bit live (i := 406) (by decide)
    have b2 := bit live (i := 444) (by decide)
    have b3 := bit live (i := 445) (by decide)
    have p1 := live.poly (e := c 444 *ₑ c 406 -ₑ c 455) (by decide)
    have p2 := live.poly (e := c 445 *ₑ c 407 -ₑ c 456) (by decide)
    simp only [total] at p1 p2
    simp only [Seal.before] at ih1 ih2
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, exists_or, or_and_right,
      exists_eq_left, ← ih1, ← ih2]
    refine ⟨or_one b1 b2 (by grind), ?_⟩
    change cell r.cur 456 = 1 ↔ _
    rw [← show cell r.cur 445 * cell r.cur 407 = cell r.cur 456 by grind]
    exact and_one b3

/-- The flags that the seal reads at the end of its chain. -/
theorem Members.flags {r : Frame} {ms : List (Nat × Frame)} (h : Members key params pvs traces events r ms) :
    (cell r.cur 120 = 1 ↔ ∃ e ∈ ms, cell e.2.cur 406 = 1) ∧
      (cell r.cur 121 = 1 ↔ ∀ e ∈ ms, cell e.2.cur 407 = 1) :=
  h.path.flags rfl rfl

/-! ## Offsets -/

/-- The number of constructors of a member. -/
def count (r : Frame) : Nat := (cell r.cur 66).val

theorem count_bound (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events member j r) : count r < 2 ^ 28 :=
  (Arrays.view (b := .expr) (id := cell r.cur 62) (len := cell r.cur 66) batch arrays
    (row.active.record (bus := 5) (start := 62) (width := 7) (by decide))).bound

private theorem sum_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

theorem Path.offset {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    (zero : x.offset = 0) : y.offset.val = (ms.map fun e => count e.2).sum := by
  induction h with
  | nil => simp [zero]
  | @snoc ms j r prior row ih =>
    have small : (cell r.cur 216).val < 2 ^ 28 := row.active.natBound (by decide)
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← ih]
    exact (sum_val (count_bound batch arrays row) small).trans (Nat.add_comm _ _)

/-- The rows before a member lead to the state that it requests. -/
theorem Path.front {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y)
    {i j : Nat} {r : Frame} (at_ : ms[i]? = some (j, r)) :
    Path key params pvs traces events x (ms.take i) (Seal.before r) := by
  induction h with
  | nil => simp at at_
  | @snoc ms j' r' prior row ih =>
    by_cases lt : i < ms.length
    · rw [List.getElem?_append_left lt] at at_
      rw [List.take_append_of_le_length (by omega)]
      exact ih at_
    · have eq : i = ms.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst eq
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at at_
      obtain ⟨rfl, rfl⟩ := at_
      simpa using prior

/-- The offset of a member counts the constructors of the members before it. -/
theorem Members.offset {r : Frame} {ms : List (Nat × Frame)} (h : Members key params pvs traces events r ms)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
    {i j : Nat} {m : Frame} (at_ : ms[i]? = some (j, m)) :
    (cell m.cur 216).val = ((ms.take i).map fun e => count e.2).sum :=
  (h.path.front at_).offset batch arrays rfl

/-- The block has one minor premise for each constructor. -/
theorem Members.minors {r : Frame} {ms : List (Nat × Frame)} (h : Members key params pvs traces events r ms)
    (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true) :
    (cell r.cur 43).val = (ms.map fun e => count e.2).sum :=
  h.path.offset batch arrays rfl

end VLean.K.Family.Seal
