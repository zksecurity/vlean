import Proof.K.Nested.Occur.Rows
import ConLeche.Kernel.Inductives.Positivity

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem fvar_of_live (store : Store key params pvs heights traces events d)
    (names : Names) {r : Frame} (live : Active params events occFvar r) :
    cell r.cur 115 = bit ((readTerm names d traces (cell r.cur 118)).nestOcc
      (readNames names d traces (cell r.cur 133)) (cell r.cur 130).val (cell r.cur 127).val) := by
  read_node 1 at 118 with store, live as src
  have sent := (live.expr (start := 118) (by decide)).fields
  have attr := (store.batch.unit_attributes store.expressions store.agrees sent).2.1
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr sent
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
  rw [← fields.2.2.2.2.2.1, ← attr, src] at bound
  simp only [VLean.Expr.fvb] at bound
  have small : (cell r.cur 120).val < 2 ^ 28 := by omega
  have below := compare_of_live live (flag := 140) (left := 120) (right := 130)
    (by intro z hz; simp only [occFvar, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    (by intro z hz; simp only [occFvar, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    small (live.natBound (col := 130) (by decide))
  have inside := compare_of_live live (flag := 146) (left := 120) (right := 127)
    (by intro z hz; simp only [occFvar, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    (by intro z hz; simp only [occFvar, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    small (live.natBound (col := 127) (by decide))
  have product := live.poly (e := .sub (.mul (.add (.lit 1) (.mul (c 140) (.lit (-1)))) (c 146)) (c 152))
    (by decide)
  have out := live.poly (e := .sub (c 152) (c 115)) (by decide)
  simp only [total, sub_eq_zero] at product out
  simp only [readTerm, src, term, id_eq, ConLeche.Expr.nestOcc]
  rw [← out, ← product, below, inside]
  by_cases lo : (cell r.cur 120).val < (cell r.cur 130).val
  · have no := Nat.not_le_of_lt lo
    by_cases hi : (cell r.cur 120).val < (cell r.cur 127).val <;>
      simp only [lo, hi, no, false_and, decide_false, decide_true, bit] <;> decide
  · have yes := Nat.le_of_not_gt lo
    by_cases hi : (cell r.cur 120).val < (cell r.cur 127).val <;>
      simp only [lo, hi, yes, true_and, and_false, decide_false, decide_true, bit] <;> decide

/-- A unit NpOcc request, using the checked expression reader and the
IndMember semantics on bus 46. Injectivity identifies positional slot
membership with membership in the translated con-leche names. -/
theorem npOcc_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOcc key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d traces))
    (names : Names) (injective : Function.Injective names.constant) {e xs lo hi b : F}
    (sent : ((181, [e, xs, lo, hi, b]), (1 : F)) ∈ events) :
    b = bit ((readTerm names d traces e).nestOcc (readNames names d traces xs) lo.val hi.val) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 181 ≠ 2) sent
    simp only [occMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [occLeaf, occFvar, occConst, occBinary, occLet, occProj, occMessage, member,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    · read_node 0 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.nestOcc, bit]
    · read_node 2 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.nestOcc, bit]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      rcases literal_of_live live (start := 115) (natBit := 137) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term,
          ConLeche.Expr.nestOcc, bit]
    · exact fvar_of_live store names live
    · read_node 3 at 118 with store, live as src
      have hit := members (live.request (bus := 46) (message := [c 120, c 133, c 115]) (by decide))
      simpa only [readTerm, src, term, ConLeche.Expr.nestOcc, contains_names names injective, total] using hit
    · read_node 4 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 181) (message := occMessage 126 139 136 133 (c 115)) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 181) (message := occMessage 127 139 136 133 (c 118)) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.nestOcc] using
        or2_of_live live (product := 146) (fun z hz => by simp [occBinary, member]; tauto) x y
    · read_node 5 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 181) (message := occMessage 126 139 136 133 (c 115)) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 181) (message := occMessage 127 139 136 133 (c 118)) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.nestOcc] using
        or2_of_live live (product := 146) (fun z hz => by simp [occBinary, member]; tauto) x y
    · read_node 6 at 124 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 181) (message := occMessage 126 139 136 133 (c 115)) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 181) (message := occMessage 127 139 136 133 (c 118)) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.nestOcc] using
        or2_of_live live (product := 146) (fun z hz => by simp [occBinary, member]; tauto) x y
    · read_node 7 at 127 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 181) (message := occMessage 129 142 139 136 (c 115)) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 181) (message := occMessage 130 142 139 136 (c 118)) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 181) (message := occMessage 131 142 139 136 (c 121)) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.nestOcc] using
        or3_of_live live (p := 149) (q := 150) (fun z hz => by simp [occLet, member]; tauto) x y z
    · read_node 8 at 121 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 181) (message := occMessage 125 136 133 130 (c 115)) (by decide)) rfl
      have out := live.column (col := 115) (rhs := c 118) (by decide)
      simp only [total] at out
      rw [← out]
      simpa only [readTerm, total, src, term, ConLeche.Expr.nestOcc] using x

end VLean.K.Nested.Occur
