import Proof.K.Judgment.Stuck.Concat

/-! The two Apps providers of AIR 226, `apps-nil` and `apps-snoc` of
`crates/vlean-circuit/src/rule.rs`. A request `[f, args, out]` on bus 61
says that `out` applies `f` to the entries of `args` from the left. The
`red-iota-string` row uses three of them to build its result. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Expressions
open Application (Store)
open LevelNorm (Member on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The empty application: the argument array in column 14 has tag zero. -/
def appsNil : Member where
  air := 226
  selector := 2
  mult := 102
  bus := 61
  message := [c 5, c 14, c 5]
  zeros := [on 2 (c 15)]
  reads := [record 2 5 14 7]
  splits := []

/-- One more argument. The array in column 48 extends the one in column 32
by the term in column 39, and the result in column 23 applies the earlier
result in column 14 to that term. -/
def appsSnoc : Member where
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

/-- Interpretation of the unit requests on bus 61. -/
def ReadsApps (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {f args out : F}, ((61, [f, args, out]), (1 : F)) ∈ events →
    readExpr d traces out =
      (Arrays.readArray d traces args).foldl VLean.Expr.app (readExpr d traces f)

theorem readsApps (store : Store key params pvs heights traces events d)
    (checked : checkApps key = true) : ReadsApps d traces events := by
  intro f args out sent
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing f args out with
  | ind length ih =>
    obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [appsNil, appsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := Stuck.array_nil h store (start := 14) (by decide) (h.poly (e := c 15) (by decide))
      rw [nil, List.foldl_nil]
    · have snoc := Stuck.array_snoc h store (start := 48) (prior := 32) (entry := 39) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 32) (by decide))
        (h.column (rhs := c 39) (by decide))
      have app : readExpr d traces (cell r.cur 23) =
          .app (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 26)) :=
        store.app (h.record (bus := 3) (start := 23) (width := 9) (by decide))
          (h.column (col := 24) (rhs := k 4) (by decide))
      rw [show cell r.cur 25 = cell r.cur 14 from h.column (rhs := c 14) (by decide),
        show cell r.cur 26 = cell r.cur 39 from h.column (rhs := c 39) (by decide)] at app
      have smaller : (Arrays.readArray d traces (cell r.cur 32)).length < length := by
        rw [← n, snoc, List.length_append]
        simp
      have prior := ih _ smaller (h.request (message := [c 5, c 32, c 14]) (by decide)) rfl
      simp only [total] at prior
      rw [snoc, List.foldl_append, app, prior]
      rfl

end VLean.K.Judgment.StringRules
