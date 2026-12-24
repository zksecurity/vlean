import Proof.K.Nested.Recursor.Reads
import Proof.K.Nested.Lift

/-! The two operations of NpMap that `nested-aux` uses, lifting (op 2) and
abstracting a prefix of variables (op 6), at any universe names. `Close.Map`
interprets every operation, but at the numeric names that op 8 needs. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc checkConcat readsConcat)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Typing (Request)
open Close (mapCons mapNil mapMembers snocZeros)
open Apps (arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- The arrays and the recursive request of a pointwise row. -/
private theorem cons_of_live (store : Store key params pvs heights traces events d)
    (concat : checkConcat key = true) (names : Names) {sel x y : Nat} {op : F}
    {zeros : List Swirl.Expr} {reads : List Interaction}
    (live : Active params events (mapCons sel op x y zeros reads) r) :
    ∃ xs ys,
      readTerms names d traces (cell r.cur (x+16)) =
        readTerm names d traces (cell r.cur x) :: readTerms names d traces xs ∧
      readTerms names d traces (cell r.cur (y+16)) =
        readTerm names d traces (cell r.cur y) :: readTerms names d traces ys ∧
      Request events 175 [op, cell r.cur 113, cell r.cur 116, cell r.cur 119, cell r.cur 100,
        cell r.cur 107, xs, ys] := by
  have empty := array_nil live store (start := 122)
    (by simp [mapCons, Close.member, arrayRecord]) (live.poly (e := c 123) (by simp [mapCons, Close.member]))
  have single {col : Nat}
      (mem : arrayRecord sel (col+9) ∈ (mapCons sel op x y zeros reads).reads)
      (fields : ∀ z ∈ snocZeros sel (col+9) 122 col, z ∈ (mapCons sel op x y zeros reads).zeros) :
      Arrays.readArray d traces (cell r.cur (col+9)) = [readExpr d traces (cell r.cur col)] := by
    have snoc := array_snoc live store (start := col+9) (prior := 122) (entry := col) mem
      (live.column (rhs := k 1) (fields _ (by simp [snocZeros, mapCons, Close.member])))
      (live.column (rhs := c 122) (fields _ (by simp [snocZeros, mapCons, Close.member])))
      (live.column (rhs := c col) (fields _ (by simp [snocZeros, mapCons, Close.member])))
    simpa [empty] using snoc
  have left := single (col := x) (by simp [mapCons, Close.member])
    (by intro z hz; simp [mapCons, Close.member, hz])
  have right := single (col := y) (by simp [mapCons, Close.member])
    (by intro z hz; simp [mapCons, Close.member, hz])
  have input := readsConcat store concat
    (live.request (bus := 60) (message := [c (x+9), c (x+23), c (x+16)])
      (by simp [mapCons, Close.member, Nat.add_assoc]))
  have output := readsConcat store concat
    (live.request (bus := 60) (message := [c (y+9), c (y+23), c (y+16)])
      (by simp [mapCons, Close.member, Nat.add_assoc]))
  simp only [total, left, right, List.singleton_append] at input output
  refine ⟨cell r.cur (x+23), cell r.cur (y+23), congrArg (List.map (term names id)) input,
    congrArg (List.map (term names id)) output, ?_⟩
  exact live.request (bus := 175)
    (message := [k op, c 113, c 116, c 119, c 100, c 107, c (x+23), c (y+23)])
    (by simp [mapCons, Close.member, Nat.add_assoc])

/-- A pointwise operation of NpMap, from the meaning of its element request. -/
private theorem map_of_request (store : Store key params pvs heights traces events d)
    (checks : HelperChecks key) (names : Names) {op : F} (which : op = 2 ∨ op = 6)
    (element : ConLeche.Expr → ConLeche.Expr) {n1 n2 n3 ea la : F}
    (lifted : op = 2 → ∀ {x y}, Request events 167 [x, n1, n2, y] →
      readTerm names d traces y = element (readTerm names d traces x))
    (abstracted : op = 6 → ∀ {x y}, Request events 171 [n1, n2, x, y] →
      readTerm names d traces y = element (readTerm names d traces x)) {xs ys : F}
    (sent : Request events 175 [op, n1, n2, n3, ea, la, xs, ys]) :
    readTerms names d traces ys = (readTerms names d traces xs).map element := by
  induction size : (readTerms names d traces xs).length generalizing xs ys with
  | zero =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checks.map (by decide : 175 ≠ 2) sent
    simp only [mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = [op, n1, n2, n3, ea, la, xs, ys] at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    all_goals first
      | exact absurd which (by decide)
      | skip
    · have src := array_nil live store (start := 125) (by decide) (live.poly (e := c 126) (by decide))
      have out := array_nil live store (start := 132) (by decide) (live.poly (e := c 133) (by decide))
      simp [readTerms, src, out]
    all_goals
      obtain ⟨_, _, input, _⟩ := cons_of_live store checks.concat names live
      exact absurd size (by simp only [Nat.reduceAdd] at input; simp [input])
  | succ n ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checks.map (by decide : 175 ≠ 2) sent
    simp only [mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = [op, n1, n2, n3, ea, la, xs, ys] at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    all_goals first
      | exact absurd which (by decide)
      | skip
    · have src := array_nil live store (start := 125) (by decide) (live.poly (e := c 126) (by decide))
      exact absurd size (by simp [readTerms, src])
    · obtain ⟨_, _, input, output, rest⟩ := cons_of_live store checks.concat names live
      simp only [Nat.reduceAdd] at input output
      have head := lifted rfl (live.request (bus := 167) (message := [c 129, c 113, c 116, c 159])
        (by decide))
      simp only [total] at head
      rw [input, output, head, ih rest (by simpa [input] using size)]
      rfl
    · obtain ⟨_, _, input, output, rest⟩ := cons_of_live store checks.concat names live
      simp only [Nat.reduceAdd] at input output
      have head := abstracted rfl (live.request (bus := 171) (message := [c 113, c 116, c 129, c 159])
        (by decide))
      simp only [total] at head
      rw [input, output, head, ih rest (by simpa [input] using size)]
      rfl

/-- `NpMap(2, amount, cutoff, …)` lifts every entry. -/
theorem npMapLift_of_request (store : Store key params pvs heights traces events d)
    (checks : HelperChecks key) (names : Names) {amount cutoff n3 ea la xs ys : F}
    (sent : Request events 175 [2, amount, cutoff, n3, ea, la, xs, ys]) :
    readTerms names d traces ys =
      (readTerms names d traces xs).map (ConLeche.Expr.liftLooseBVars amount.val cutoff.val) :=
  map_of_request store checks names (.inl rfl) _
    (fun _ _ _ request => Lift.npLift_of_request store checks.lift names request)
    (fun impossible => absurd impossible (by decide)) sent

/-- `NpMap(6, n, cursor, …)` abstracts the first `n` variables of every entry. -/
theorem npMapAbstract_of_request (store : Store key params pvs heights traces events d)
    (checks : HelperChecks key) (names : Names) {n cursor n3 ea la xs ys : F}
    (sent : Request events 175 [6, n, cursor, n3, ea, la, xs, ys]) :
    readTerms names d traces ys =
      (readTerms names d traces xs).map (ConLeche.Expr.abstractPrefix n.val cursor.val) :=
  map_of_request store checks names (.inr rfl) _ (fun impossible => absurd impossible (by decide))
    (fun _ _ _ request =>
      Close.npAbsPre_of_request store checks.prefixed checks.abs checks.range names request) sent

end VLean.K.Nested.Recursor
