import Proof.K.Nested.Occur.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open LevelNorm (on eq need natural)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem loose_of_request (store : Store key params pvs heights traces events d)
    (checked : checkBOcc key = true) (names : Names) {e i b : F}
    (sent : ((186, [e, i, b]), (1 : F)) ∈ events) :
    b = bit ((readTerm names d traces e).hasLooseBVar i.val) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e i b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 186 ≠ 2) sent
    simp only [boccMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [boccSkip, boccBvar, boccLeaf, boccBinary, boccLet, boccProj, member,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have src := (live.expr (start := 115) (by decide)).fields
      have diff := live.bound (s := splitAt 25 (.add (.mul (c 120) (k (-1))) (c 124)) 127)
        (by decide) live.live
      have val : total params r (.add (.mul (c 120) (k (-1))) (c 124)) =
          cell r.cur 124 - cell r.cur 120 := by simp only [total]; grind
      simp only [splitAt, val] at diff
      have bound := Instantiation.lbr_le store.batch store.expressions store.agrees src diff
      have safe := ConLeche.Expr.hasLooseBVar_eq_false_of_bound (readTerm names d traces (cell r.cur 115))
        (cell r.cur 124).val ((CoreSoundness.boundedTerm names id _).trans_le bound)
      rw [safe]
      rfl
    · read_node 0 at 118 with store, live as src
      have test := live.test (value := .add (.mul (c 120) (k (-1))) (c 127)) (bit := 132) (inverse := 133)
        (by intro z hz; simp only [boccBvar, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
      have out := live.poly (e := .sub (c 132) (c 115)) (by decide)
      simp only [total, sub_eq_zero] at out
      simp only [total] at test
      have diff : cell r.cur 120 * (-1 : F) + cell r.cur 127 = cell r.cur 127 - cell r.cur 120 := by grind
      rw [← out, test]
      simp only [diff, bit_decide_eq]
      simp only [readTerm, src, term, ConLeche.Expr.hasLooseBVar]
    · read_node 1 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasLooseBVar, bit]
    · read_node 2 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasLooseBVar, bit]
    · read_node 3 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasLooseBVar, bit]
    · obtain ⟨row, src, ht, hx, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      rcases literal_of_live live (start := 115) (natBit := 127) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term,
          ConLeche.Expr.hasLooseBVar, bit]
    · read_node 4 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term] ; omega))
        (live.request (bus := 186) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 186) (message := [c 127, c 133, c 118]) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.hasLooseBVar] using
        or2_of_live live (product := 138) (fun z hz => by simp [boccBinary, member]; tauto) x y
    · read_node 5 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term] ; omega))
        (live.request (bus := 186) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 186) (message := [c 127, .add (k 1) (c 133), c 118]) (by decide)) rfl
      simp only [total] at x y
      rw [valAddOne (live.natBound (col := 133) (by decide))] at y
      simpa only [readTerm, total, src, term, ConLeche.Expr.hasLooseBVar] using
        or2_of_live live (product := 138) (fun z hz => by simp [boccBinary, member]; tauto) x y
    · read_node 6 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term] ; omega))
        (live.request (bus := 186) (message := [c 126, c 133, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 186) (message := [c 127, .add (k 1) (c 133), c 118]) (by decide)) rfl
      simp only [total] at x y
      rw [valAddOne (live.natBound (col := 133) (by decide))] at y
      simpa only [readTerm, total, src, term, ConLeche.Expr.hasLooseBVar] using
        or2_of_live live (product := 138) (fun z hz => by simp [boccBinary, member]; tauto) x y
    · read_node 7 at 127 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term] ; omega))
        (live.request (bus := 186) (message := [c 129, c 136, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term] ; omega))
        (live.request (bus := 186) (message := [c 130, c 136, c 118]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 186) (message := [c 131, .add (k 1) (c 136), c 121]) (by decide)) rfl
      simp only [total] at x y z
      rw [valAddOne (live.natBound (col := 136) (by decide))] at z
      simpa only [readTerm, total, src, term, ConLeche.Expr.hasLooseBVar] using
        or3_of_live live (p := 141) (q := 142) (fun z hz => by simp [boccLet, member]; tauto) x y z
    · read_node 8 at 121 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 186) (message := [c 125, c 130, c 115]) (by decide)) rfl
      have out := live.column (col := 115) (rhs := c 118) (by decide)
      simp only [total] at out
      rw [← out]
      simpa only [readTerm, total, src, term, ConLeche.Expr.hasLooseBVar] using x

/-- A unit request on bus 186 reports the executed con-leche bound-variable occurrence test. -/
theorem npBOcc_of_request (store : Store key params pvs heights traces events d)
    (checked : checkBOcc key = true) (names : Names) {e i b : F}
    (sent : ((186, [e, i, b]), (1 : F)) ∈ events) :
    b = bit ((readTerm names d traces e).hasLooseBVarB i.val) := by
  rw [ConLeche.Expr.hasLooseBVarB_eq]
  exact loose_of_request store checked names sent

end VLean.K.Nested.Occur
