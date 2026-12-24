import Proof.K.Judgment.Grouped.Premises

/-! Interpretation of unit requests on the Apps bus (61): the output is the
function applied to the entries of the argument array in order. The two
providers are members 2 and 3 of AIR 226, `Rule::apps` in
`crates/vlean-circuit/src/rule.rs`. The request of the snoc member is on
the prior array, which is shorter. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `apps-nil`. Fields f 5, args 14. The array is empty. -/
def appsNil : LevelNorm.Member where
  air := 226
  selector := 2
  mult := 102
  bus := 61
  message := [c 5, c 14, c 5]
  zeros := [on 2 (c 15)]
  reads := [record 2 5 14 7]
  splits := []

/-- `apps-snoc`. Fields f 5, g 14, out 23, prior 32, x 39, args 48. The
array is `prior` extended by `x` and `out` is the application of `g` to `x`. -/
def appsSnoc : LevelNorm.Member where
  air := 226
  selector := 3
  mult := 103
  bus := 61
  message := [c 5, c 48, c 23]
  zeros := app 3 23 14 39 ++ [eq 3 49 (k 1), eq 3 50 (c 32), eq 3 51 (c 39)]
  reads := [record 3 3 23 9, record 3 5 48 7, need 3 61 [c 5, c 32, c 14]]
  splits := []

def appsMembers : List LevelNorm.Member := [appsNil, appsSnoc]

/-- Every interaction on bus 61 is a request with a bit count or one of
the two providers of AIR 226. -/
def checkApps (key : OracleCircuit) : Bool := Normal.checkBus key 61 appsMembers

def ReadsApps (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {f args out : F}, ((61, [f, args, out]), (1 : F)) ∈ events →
    readExpr d traces out =
      (Arrays.readArray d traces args).foldl VLean.Expr.app (readExpr d traces f)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem readsApps (store : Store key params pvs heights traces events d)
    (inventory : checkApps key = true) : ReadsApps d traces events := by
  intro f args out sent
  induction size : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing f args out with
  | ind _ ih =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch inventory (by decide) sent
    simp only [appsMembers, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [appsNil, appsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have array : ((5, [cell r.cur 14, cell r.cur 15, cell r.cur 16, cell r.cur 17,
          cell r.cur 18, cell r.cur 19, cell r.cur 20]), (1 : F)) ∈ events :=
        h.record (bus := 5) (start := 14) (width := 7) (by decide)
      have tag : cell r.cur 15 = 0 := h.poly (e := c 15) (by decide)
      rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
        array).2.2.2 with ⟨_, nil⟩ | ⟨snoc, _, _⟩
      · rw [nil]
        rfl
      · exact ((by decide : (0 : F) ≠ 1) (tag.symm.trans snoc)).elim
    · have array : ((5, [cell r.cur 48, cell r.cur 49, cell r.cur 50, cell r.cur 51,
          cell r.cur 52, cell r.cur 53, cell r.cur 54]), (1 : F)) ∈ events :=
        h.record (bus := 5) (start := 48) (width := 7) (by decide)
      have tag : cell r.cur 49 = 1 := h.column (rhs := k 1) (by decide)
      have prior : cell r.cur 50 = cell r.cur 32 := h.column (rhs := c 32) (by decide)
      have entry : cell r.cur 51 = cell r.cur 39 := h.column (rhs := c 39) (by decide)
      rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
        array).2.2.2 with ⟨nil, _⟩ | ⟨_, _, snoc⟩
      · exact ((by decide : (1 : F) ≠ 0) (tag.symm.trans nil)).elim
      · rw [prior, entry] at snoc
        have shape := app_read h store (node := 23) (fn := 14) (arg := 39) (by decide)
          (by decide)
        have child : ((61, [cell r.cur 5, cell r.cur 32, cell r.cur 14]), (1 : F)) ∈ events :=
          h.request (message := [c 5, c 32, c 14]) (by decide)
        have smaller : (Arrays.readArray d traces (cell r.cur 32)).length <
            (Arrays.readArray d traces (cell r.cur 48)).length := by
          rw [snoc]
          simp
        have earlier := ih _ (size ▸ smaller) child rfl
        rw [shape, snoc, List.foldl_append, earlier]
        rfl

end VLean.K.Judgment.Grouped
