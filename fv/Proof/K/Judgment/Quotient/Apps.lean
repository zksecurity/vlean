import Proof.K.Judgment.Stuck.Concat

/-! Interpretation of the two Apps providers in AIR 226. A snoc step uses
the earlier array identifier from its checked array-store read. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Quotient
open Swirl Expressions
open LevelNorm (Member eq need on)
open Normal (record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def appsNil : Member where
  air := 226
  selector := 2
  mult := 102
  bus := 61
  message := [c 5, c 14, c 5]
  zeros := [on 2 (c 15)]
  reads := [record 2 5 14 7]
  splits := []

private def appsSnoc : Member where
  air := 226
  selector := 3
  mult := 103
  bus := 61
  message := [c 5, c 48, c 23]
  zeros := [eq 3 49 (k 1), eq 3 50 (c 32), eq 3 51 (c 39),
    eq 3 24 (k 4), eq 3 25 (c 14), eq 3 26 (c 39)]
  reads := [record 3 5 48 7, record 3 3 23 9, need 3 61 [c 5, c 32, c 14]]
  splits := []

def checkApps (key : OracleCircuit) : Bool := Normal.checkBus key 61 [appsNil, appsSnoc]

def ReadsApps (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {f xs out : F}, ((61, [f, xs, out]), (1 : F)) ∈ events →
    readExpr d traces out = (Arrays.readArray d traces xs).foldl VLean.Expr.app (readExpr d traces f)

theorem readsApps {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} (store : Application.Store key params pvs heights traces events d)
    (checked : checkApps key = true) : ReadsApps d traces events := by
  intro f xs out sent
  induction n : (Arrays.readArray d traces xs).length using Nat.strong_induction_on generalizing f xs out with
  | ind length ih =>
    obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [appsNil, appsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [Stuck.array_nil h store (start := 14) (by decide) (h.poly (e := c 15) (by decide))]
      rfl
    · have snoc := Stuck.array_snoc h store (start := 48) (prior := 32) (entry := 39) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 32) (by decide))
        (h.column (rhs := c 39) (by decide))
      have smaller : (Arrays.readArray d traces (cell r.cur 32)).length < length := by
        rw [← n, snoc, List.length_append]
        simp
      have prior := ih _ smaller (h.request (message := [c 5, c 32, c 14]) (by decide)) rfl
      have app := store.app (h.expr (start := 23) (by decide)).fields
        (h.column (col := 24) (rhs := k 4) (by decide))
      change readExpr d traces (cell r.cur 23) =
        .app (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 26)) at app
      simp only [total] at prior
      have fn : cell r.cur 25 = cell r.cur 14 := h.column (rhs := c 14) (by decide)
      have arg : cell r.cur 26 = cell r.cur 39 := h.column (rhs := c 39) (by decide)
      rw [snoc, List.foldl_append, app, fn, arg, prior]
      rfl

end VLean.K.Judgment.Quotient
