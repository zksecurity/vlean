import Proof.K.Judgment.Iota.Premises

/-! The two Apps providers of AIR 226, from
`Rule::construction("apps", _)`. The relation is read from the provider
rows by induction on the array of arguments. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `apps-nil`. Fields head 5, args 14. The array is empty. -/
private def appsNil : LevelNorm.Member where
  air := 226
  selector := 2
  mult := 102
  bus := 61
  message := [c 5, c 14, c 5]
  zeros := [on 2 (c 15)]
  reads := [record 2 5 14 7]
  splits := []

/-- `apps-snoc`. Fields head 5, function 14, out 23, prior 32, last 39,
args 48. The array ends in `last`, and `out` applies the result for the
prior array to it. -/
private def appsSnoc : LevelNorm.Member where
  air := 226
  selector := 3
  mult := 103
  bus := 61
  message := [c 5, c 48, c 23]
  zeros := [eq 3 49 (k 1), eq 3 50 (c 32), eq 3 51 (c 39),
    eq 3 24 (k 4), eq 3 25 (c 14), eq 3 26 (c 39)]
  reads := [record 3 3 23 9, record 3 5 48 7, need 3 61 [c 5, c 32, c 14]]
  splits := []

def checkApps (key : OracleCircuit) : Bool := Normal.checkBus key 61 [appsNil, appsSnoc]

#guard Generated.candidateCircuit.any checkApps

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem readsApps (store : Store key params pvs heights traces events d)
    (checked : checkApps key = true) : ReadsApps d traces events := by
  intro head args out sent
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing head args out with
  | ind length ih =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [appsNil, appsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := Stuck.array_nil h store (start := 14) (by decide)
        (h.poly (e := c 15) (by decide))
      rw [nil]
      rfl
    · have argsSnoc := Stuck.array_snoc h store (start := 48) (prior := 32) (entry := 39)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 32) (by decide))
        (h.column (rhs := c 39) (by decide))
      have smaller : (Arrays.readArray d traces (cell r.cur 32)).length < length := by
        rw [← n, argsSnoc, List.length_append]
        simp
      have prior := ih _ smaller (h.request (message := [c 5, c 32, c 14]) (by decide)) rfl
      simp only [total] at prior
      have outApp : readExpr d traces (cell r.cur 23) =
          .app (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 26)) :=
        store.app (h.expr (start := 23) (by decide)).fields (h.column (rhs := k 4) (by decide))
      have fn : cell r.cur 25 = cell r.cur 14 := h.column (rhs := c 14) (by decide)
      have arg : cell r.cur 26 = cell r.cur 39 := h.column (rhs := c 39) (by decide)
      rw [outApp, fn, arg, argsSnoc, List.foldl_append, prior]
      rfl

end VLean.K.Judgment.Iota
