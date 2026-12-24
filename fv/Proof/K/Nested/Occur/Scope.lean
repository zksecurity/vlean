import Proof.K.Nested.Occur.Collections
import ConLeche.Verify.Shift

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- A unit NpWsc request certifies con-leche's well-scoped free-variable
annotations. Binder bodies use the same free-variable depth. -/
theorem npWsc_of_request (store : Store key params pvs heights traces events d)
    (checked : checkWsc key = true) (names : Names) {e depth : F}
    (sent : ((188, [e, depth]), (1 : F)) ∈ events) :
    ConLeche.Expr.WScoped depth.val (readTerm names d traces e) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e depth with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 188 ≠ 2) sent
    simp only [wscMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [wscFvar, wscTag, wscNode, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · read_node 1 at 118 with store, live as src
      have request := (live.expr (start := 118) (by decide)).fields
      have attr := (store.batch.unit_attributes store.expressions store.agrees request).2.1
      obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr request
      have fields := fields_eq found
      simp only [List.cons.injEq, and_true] at fields
      have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
      rw [← fields.2.2.2.2.2.1, ← attr, src] at bound
      simp only [VLean.Expr.fvb] at bound
      have small : (cell r.cur 120).val < 2 ^ 28 := by omega
      have diff := live.bound (s := splitAt 42 (.add (.add (k (-1)) (c 115)) (.mul (c 120) (k (-1)))) 127)
        (by decide) live.live
      have lt := Instantiation.lt_of_split small diff (right := cell r.cur 115)
        (by simp only [splitAt, total]; grind)
      have ty := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 121, c 120]) (by decide)) rfl
      simpa only [readTerm, total, src, term, id_eq, ConLeche.Expr.WScoped] using And.intro lt ty
    · read_node 4 at 118 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 188) (message := [c 120, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 121, c 115]) (by decide)) rfl
      simp only [readTerm, src, term, ConLeche.Expr.WScoped]
      exact ⟨x, y⟩
    · read_node 5 at 118 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 188) (message := [c 120, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 121, c 115]) (by decide)) rfl
      simp only [readTerm, src, term, ConLeche.Expr.WScoped]
      exact ⟨x, y⟩
    · read_node 6 at 118 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 188) (message := [c 120, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 121, c 115]) (by decide)) rfl
      simp only [readTerm, src, term, ConLeche.Expr.WScoped]
      exact ⟨x, y⟩
    · read_node 7 at 118 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 188) (message := [c 120, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 188) (message := [c 121, c 115]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 122, c 115]) (by decide)) rfl
      simp only [readTerm, src, term, ConLeche.Expr.WScoped]
      exact ⟨x, y, z⟩
    · read_node 8 at 118 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 188) (message := [c 122, c 115]) (by decide)) rfl
      simp only [readTerm, src, term, ConLeche.Expr.WScoped]
      exact x
    · read_node 0 at 118 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.WScoped]
    · read_node 2 at 118 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.WScoped]
    · read_node 3 at 118 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.WScoped]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 118) (by decide)
      rcases literal_of_live live (start := 118) (natBit := 127) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term, ConLeche.Expr.WScoped]

/-- Every entry at or after the index of a unit NpWscA request is well scoped. -/
theorem npWscA_of_request (store : Store key params pvs heights traces events d)
    (checked : checkWscA key = true) (wsc : checkWsc key = true) (get : Arrays.checkGet key = true)
    (names : Names) {xs depth j : F} (sent : ((189, [xs, depth, j]), (1 : F)) ∈ events) :
    ∀ x ∈ (readTerms names d traces xs).drop j.val, ConLeche.Expr.WScoped depth.val x := by
  induction rank : (readTerms names d traces xs).length - j.val using Nat.strong_induction_on
      generalizing xs j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 189 ≠ 2) sent
    simp only [wscArrayMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [wscArrayEnd, wscArrayStep, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · obtain ⟨len, small⟩ := array_length store live (start := 121) (by decide)
      have diff := live.bound (s := splitAt 52 (.add (c 118) (.mul (c 125) (k (-1)))) 128) (by decide) live.live
      have le := le28 small diff (right := cell r.cur 118) (by simp only [splitAt, total]; grind)
      have stop : (readTerms names d traces (cell r.cur 121)).length ≤ (cell r.cur 118).val := by
        simpa only [List.length_map, len] using le
      simp [List.drop_eq_nil_of_le stop]
    · have getSent : ((8, [cell r.cur 130, cell r.cur 127, cell r.cur 118]), (1 : F)) ∈ events :=
        live.request (bus := 8) (message := [c 130, c 127, c 118]) (by decide)
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp (getTermAt store get names getSent)
      have next := valAddOne (live.natBound (col := 127) (by decide))
      have childSent : ((189, [cell r.cur 130, cell r.cur 115, 1 + cell r.cur 127]), (1 : F)) ∈ events :=
        live.request (bus := 189) (message := [c 130, c 115, .add (k 1) (c 127)]) (by decide)
      have shorter : (readTerms names d traces (cell r.cur 130)).length - (1 + cell r.cur 127).val <
          (readTerms names d traces (cell r.cur 130)).length - (cell r.cur 127).val := by rw [next]; omega
      have rest := ih _ (rank ▸ shorter) childSent rfl
      have head := npWsc_of_request store wsc names
        (live.request (bus := 188) (message := [c 118, c 115]) (by decide))
      rw [List.drop_eq_getElem_cons inside, entry]
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact head
      · apply rest
        rwa [next]

end VLean.K.Nested.Occur
