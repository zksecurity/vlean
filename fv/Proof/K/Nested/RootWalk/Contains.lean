import Proof.K.Nested.RootWalk.Inventory
import Proof.K.Nested.Select.Premises

/-! The two `Contains` rules (bus 68) in AIR 218. A request with result one
finds its expression in the decoded array. The step rule of `NpFields` uses
only that direction. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (Member on eq need natural)
open Apps (exprRecord arrayRecord)
open Infer (Unit Bundle readE readA)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def containsNil : Member :=
  { air := 218, selector := 6, mult := 109, bus := 68, message := [c 25, c 16, k 0],
    zeros := [eq 6 6 (k 1), on 6 (c 26)], reads := [exprRecord 6 16, arrayRecord 6 25], splits := [] }

def containsSnoc : Member :=
  { air := 218, selector := 7, mult := 110, bus := 68, message := [c 47, c 38, c 16],
    zeros := [eq 7 7 (k 1), eq 7 48 (k 1), eq 7 49 (c 22), eq 7 50 (c 29),
      on 7 ((c 29 *ₑ k (-1) +ₑ c 38) *ₑ c 54),
      on 7 ((c 29 *ₑ k (-1) +ₑ c 38) *ₑ c 55 -ₑ (k 1 +ₑ c 54 *ₑ k (-1))),
      on 7 (c 54 *ₑ c 19 -ₑ c 56), on 7 (c 19 +ₑ c 54 +ₑ c 56 *ₑ k (-1) -ₑ c 16)],
    reads := [arrayRecord 7 22, exprRecord 7 29, exprRecord 7 38, arrayRecord 7 47,
      need 7 68 [c 22, c 38, c 19]],
    splits := [natural 7 16, natural 7 19] }

def containsMembers : List Member := [containsNil, containsSnoc]

def checkContains (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 68 containsMembers

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem contains_of_request (store : Store key params pvs heights traces events d)
    (checked : checkContains key = true) {xs x : F} (sent : Unit events 68 [xs, x, 1]) :
    readExpr d traces x ∈ Arrays.readArray d traces xs := by
  induction rank : (Arrays.readArray d traces xs).length using Nat.strong_induction_on generalizing xs with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch checked (by decide : 68 ≠ 2) sent
    simp only [containsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
    · exact absurd payload.2.2 (by decide)
    · obtain ⟨rfl, rfl, result⟩ := payload
      have snoc := array_snoc live store (start := 47) (prior := 22) (entry := 29) (by decide)
        (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 22) (by decide))
        (live.column (rhs := c 29) (by decide))
      rw [snoc, List.mem_append, List.mem_singleton]
      by_cases same : cell r.cur 38 = cell r.cur 29
      · exact .inr (by rw [same])
      · have clear := live.test (value := c 29 *ₑ k (-1) +ₑ c 38) (bit := 54) (inverse := 55) (by decide)
        have both := live.poly (e := c 54 *ₑ c 19 -ₑ c 56) (by decide)
        have either := live.poly (e := c 19 +ₑ c 54 +ₑ c 56 *ₑ k (-1) -ₑ c 16) (by decide)
        rw [ite_eq_right (fun zero => same (by simp only [total] at zero; grind))] at clear
        simp only [total] at both either
        have rest : cell r.cur 19 = 1 := by
          rw [clear] at both either
          grind
        refine .inl (ih _ ?_ (rest ▸ live.request (bus := 68) (message := [c 22, c 38, c 19])
          (by decide)) rfl)
        rw [← rank, snoc]
        simp

theorem containsReads {B : Bundle}
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkContains key = true) {xs x : F} (sent : Unit events 68 [xs, x, 1]) :
    readE B d traces x ∈ readA B d traces xs :=
  List.mem_map_of_mem (contains_of_request store checked sent)

end VLean.K.Nested.RootWalk
