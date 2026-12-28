import Proof.K.Family.Constructors.Rows
import Spec.Rules.Families.RecursiveDirect

/-! The two structural helpers of the constructor rules: `LamPrefix` (bus 49)
walks the binders of a rule body along those of the recursor type, and
`BvarApp` (bus 50) reads the recursive call as the recursor applied to
consecutive bound variables. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem lamPrefix_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {ty e n body : F}
    (sent : ((49, [ty, e, n, body]), (1 : F)) ∈ events) :
    LamPrefix (readExpr d traces ty) (readExpr d traces e) n.val (readExpr d traces body) := by
  induction size : n.val using Nat.strong_induction_on generalizing ty e n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (bus_of_inventory checked (bus := 49) (members := prefixMembers) (by simp [buses])) (by decide) sent
    simp only [prefixMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [prefixNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
      exact .lam_prefix_nil _ _
    · simp only [prefixStep, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have pi := node_pi store live (id := 33) (start := 34) (by decide) (by decide)
      have lam := node_lam store live (id := 12) (start := 13) (by decide) (by decide)
      rw [show cell r.cur (34 + 2) = cell r.cur 42 from live.column (rhs := c 42) (by decide)] at pi
      rw [show cell r.cur (13 + 1) = cell r.cur 35 from live.column (rhs := c 35) (by decide),
        show cell r.cur (13 + 2) = cell r.cur 21 from live.column (rhs := c 21) (by decide)] at lam
      have gap : (-1 + cell r.cur 30).val < 2 ^ 28 :=
        live.bound (s := ⟨c 5, k (-1) +ₑ c 30, 60, 61⟩) (by decide) live.live
      have next : (cell r.cur 30).val = (-1 + cell r.cur 30).val + 1 := by
        have grown := succ_val gap
        rwa [show 1 + (-1 + cell r.cur 30) = cell r.cur 30 by grind] at grown
      have prior := ih (-1 + cell r.cur 30).val (by omega)
        (live.request (bus := 49) (message := [c 42, c 21, k (-1) +ₑ c 30, c 51]) (by decide)) rfl
      rw [← size, pi, lam, next]
      exact .lam_prefix_step _ _ _ _ _ prior

/-- The arguments of `BvarApp(e, head, i, n)`: `n` consecutive bound
variables that end at `i`. -/
def bvarArgs (i n : Nat) : List VLean.Expr := (List.range n).reverse.map fun j => .bvar (i + j)

theorem bvarArgs_succ (i n : Nat) : bvarArgs i (n+1) = bvarArgs (i+1) n ++ [.bvar i] := by
  simp [bvarArgs, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem bvarApp_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {e head i n : F}
    (sent : ((50, [e, head, i, n]), (1 : F)) ∈ events) :
    readExpr d traces e = apps (readExpr d traces head) (bvarArgs i.val n.val) := by
  induction size : n.val using Nat.strong_induction_on generalizing e i n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (bus_of_inventory checked (bus := 50) (members := bvarMembers) (by simp [buses])) (by decide) sent
    simp only [bvarMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [bvarNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
      rfl
    · simp only [bvarSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have app := node_app store live (id := 12) (start := 13) (by decide) (by decide)
      have last := node_bvar store live (id := 15) (start := 45) (by decide) (by decide)
      rw [show cell r.cur (13 + 1) = cell r.cur 21 from live.column (rhs := c 21) (by decide),
        show readExpr d traces (cell r.cur (13 + 2)) = _ from last,
        show cell r.cur (45 + 1) = cell r.cur 39 from live.column (rhs := c 39) (by decide)] at app
      have gap : (-1 + cell r.cur 42).val < 2 ^ 28 :=
        live.bound (s := ⟨c 7, k (-1) +ₑ c 42, 53, 54⟩) (by decide) live.live
      have next : (cell r.cur 42).val = (-1 + cell r.cur 42).val + 1 := by
        have grown := succ_val gap
        rwa [show 1 + (-1 + cell r.cur 42) = cell r.cur 42 by grind] at grown
      have prior := ih (-1 + cell r.cur 42).val (by omega)
        (live.request (bus := 50) (message := [c 21, c 30, k 1 +ₑ c 39, k (-1) +ₑ c 42]) (by decide)) rfl
      simp only [total] at prior
      rw [succ_val (live.natBound (col := 39) (by decide))] at prior
      rw [app, prior, ← size, next, bvarArgs_succ]
      simp [apps]

end VLean.K.Family.Constructors
