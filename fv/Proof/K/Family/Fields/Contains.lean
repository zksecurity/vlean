import Proof.K.Family.Fields.Inventory

/-! The exact value of a `Contains` request (bus 68): the bit says whether
the identifier occurs among the identifiers of the array. A bit of one gives
an occurrence of the expression itself. A bit of zero does not deny one,
because two identifiers of the store may hold the same expression. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request record)
open LevelNorm (Member)
open Nested.RootWalk (containsMembers containsNil containsSnoc checkContains)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The field bit of a proposition's truth value. -/
def flag (b : Bool) : F := if b then 1 else 0

theorem flag_or (a b : Bool) : flag a + flag b + flag a * flag b * -1 = flag (a || b) := by
  cases a <;> cases b <;> decide

theorem flag_and (a b : Bool) : flag a * flag b = flag (a && b) := by
  cases a <;> cases b <;> decide

theorem flag_true {b : Bool} : flag b = 1 ↔ b = true := by cases b <;> decide

theorem flag_injective : Function.Injective flag := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The entry identifiers of an expression array of the batch. -/
noncomputable abbrev entries (traces : List (Option Trace)) (xs : F) : List F :=
  Arrays.Kind.expr.read traces xs

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

theorem entries_nil (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : record m.selector 5 start 7 ∈ m.reads) (tag : cell r.cur (start + 1) = 0) :
    entries traces (cell r.cur start) = [] := by
  rcases (Arrays.view (b := .expr) store.batch store.arrays (h.record mem)).cases with
    ⟨_, nil⟩ | ⟨one, _⟩
  · exact nil
  · exact ((by decide : (0 : F) ≠ 1) (tag.symm.trans one)).elim

theorem entries_snoc (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start prior entry : Nat}
    (mem : record m.selector 5 start 7 ∈ m.reads) (tag : cell r.cur (start + 1) = 1)
    (prev : cell r.cur (start + 2) = cell r.cur prior)
    (last : cell r.cur (start + 3) = cell r.cur entry) :
    (cell r.cur prior).val < (cell r.cur start).val ∧
    entries traces (cell r.cur start) =
      entries traces (cell r.cur prior) ++ [cell r.cur entry] := by
  rcases (Arrays.view (b := .expr) store.batch store.arrays (h.record mem)).cases with
    ⟨zero, _⟩ | ⟨_, lt, snoc⟩
  · exact ((by decide : (0 : F) ≠ 1) (zero.symm.trans tag)).elim
  · rw [prev] at lt snoc
    rw [last] at snoc
    exact ⟨lt, snoc⟩

/-- A unit `Contains` request states membership of the identifier. -/
theorem contains_value (store : Store key params pvs heights traces events d)
    (checked : checkContains key = true) {xs x b : F}
    (sent : ((68, [xs, x, b]), (1 : F)) ∈ events) :
    b = flag (decide (x ∈ entries traces xs)) := by
  induction rank : xs.val using Nat.strong_induction_on generalizing xs b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch checked (by decide : 68 ≠ 2) sent
    simp only [containsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [entries_nil live store (start := 25) (by decide) (live.poly (e := c 26) (by decide))]
      rfl
    · obtain ⟨lt, snoc⟩ := entries_snoc live store (start := 47) (prior := 22) (entry := 29)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 22) (by decide))
        (live.column (rhs := c 29) (by decide))
      have inner := ih _ (rank ▸ lt)
        (live.request (bus := 68) (message := [c 22, c 38, c 19]) (by decide)) rfl
      have hit := live.test (value := c 29 *ₑ k (-1) +ₑ c 38) (bit := 54) (inverse := 55)
        (by decide)
      have both := live.poly (e := c 54 *ₑ c 19 -ₑ c 56) (by decide)
      have either := live.poly (e := c 19 +ₑ c 54 +ₑ c 56 *ₑ k (-1) -ₑ c 16) (by decide)
      have same : cell r.cur 54 = flag (decide (cell r.cur 38 = cell r.cur 29)) := by
        rw [hit]
        by_cases eq : cell r.cur 38 = cell r.cur 29
        · rw [ite_eq_left (by simp only [total, eq]; grind)]
          simp [flag, eq]
        · rw [ite_eq_right (fun zero => eq (by simp only [total] at zero; grind))]
          simp [flag, eq]
      simp only [total] at both either inner
      have value : cell r.cur 16 = flag (decide (cell r.cur 38 ∈ entries traces (cell r.cur 22)) ||
          decide (cell r.cur 38 = cell r.cur 29)) := by
        refine Eq.trans ?_ (flag_or _ _)
        refine Eq.trans ?_ (congrArg₂ (fun a b => a + b + a * b * -1) inner same)
        grind
      rw [value, snoc]
      congr 1
      simp [Bool.decide_or]

/-- A visible field occurs in the array that the batch denotes. -/
theorem contains_expr {xs x : F} (mem : x ∈ entries traces xs) :
    readExpr d traces x ∈ Arrays.readArray d traces xs :=
  List.mem_map_of_mem mem

end VLean.K.Family.Fields
