import Proof.K.Nested.Occur.Collections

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

private theorem fvarRange_term (names : Names) (e : VLean.Expr) :
    (term names id e).fvarRange = e.fvb := by
  induction e <;> simp_all [term, ConLeche.Expr.fvarRange, VLean.Expr.fvb, Nat.max_assoc]

/-- Every checked NpLBB unit request establishes the loose-bound-variable
cutoff, including the shortcut that reads the exact store bound. -/
theorem npLBB_of_request (store : Store key params pvs heights traces events d)
    (checked : checkLBB key = true) (names : Names) {e depth : F}
    (sent : ((194, [e, depth]), (1 : F)) ∈ events) :
    (readTerm names d traces e).looseBVarsBounded depth.val = true := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e depth with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 194 ≠ 2) sent
    simp only [lbbMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lbbNode, lbbTag, lbbBvar, lbbBound, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · read_node 0 at 115 with store, live as src
      have request := (live.expr (start := 115) (by decide)).fields
      have attr := (store.batch.unit_attributes store.expressions store.agrees request).1
      obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr request
      have fields := fields_eq found
      simp only [List.cons.injEq, and_true] at fields
      have bound := (store.batch.checkedRow store.expressions found).attributesBound.1
      rw [← fields.2.2.2.2.1, ← attr, src] at bound
      simp only [VLean.Expr.lbr] at bound
      have small : (cell r.cur 117).val < 2 ^ 28 := by omega
      have diff := live.bound (s := splitAt 71 (.add (.add (k (-1)) (.mul (c 117) (k (-1)))) (c 124)) 127)
        (by decide) live.live
      have lt := Instantiation.lt_of_split small diff (right := cell r.cur 124)
        (by simp only [splitAt, total]; grind)
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, lt]
    · read_node 1 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded]
    · read_node 2 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded]
    · read_node 3 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      rcases literal_of_live live (start := 115) (natBit := 127) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term, ConLeche.Expr.looseBVarsBounded]
    · read_node 4 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 194) (message := [c 117, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 194) (message := [c 118, c 124]) (by decide)) rfl
      simp only [total] at x y
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, x, y]
    · read_node 5 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 194) (message := [c 117, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 194) (message := [c 118, .add (k 1) (c 124)]) (by decide)) rfl
      simp only [total] at x y
      rw [valAddOne (live.natBound (col := 124) (by decide))] at y
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, x, y]
    · read_node 6 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 194) (message := [c 117, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 194) (message := [c 118, .add (k 1) (c 124)]) (by decide)) rfl
      simp only [total] at x y
      rw [valAddOne (live.natBound (col := 124) (by decide))] at y
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, x, y]
    · read_node 7 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 194) (message := [c 117, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 194) (message := [c 118, c 124]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 194) (message := [c 119, .add (k 1) (c 124)]) (by decide)) rfl
      simp only [total] at x y z
      rw [valAddOne (live.natBound (col := 124) (by decide))] at z
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, x, y, z]
    · read_node 8 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 194) (message := [c 119, c 124]) (by decide)) rfl
      simp only [total] at x
      simp [readTerm, src, term, ConLeche.Expr.looseBVarsBounded, x]
    · have diff := live.bound (s := splitAt 114 (.add (.mul (c 120) (k (-1))) (c 124)) 127)
        (by decide) live.live
      have field : total params r (.add (.mul (c 120) (k (-1))) (c 124)) =
          cell r.cur 124 - cell r.cur 120 := by simp only [total]; grind
      simp only [splitAt, field] at diff
      have bound := Instantiation.lbr_le store.batch store.expressions store.agrees
        (live.expr (start := 115) (by decide)).fields diff
      exact ConLeche.Expr.looseBVarsBounded_iff.mpr ((CoreSoundness.boundedTerm names id _).trans_le bound)

/-- Every checked NpNoFv unit request establishes the absence of free variables. -/
theorem npNoFv_of_request (store : Store key params pvs heights traces events d)
    (checked : checkNoFv key = true) (names : Names) {e : F}
    (sent : ((195, [e]), (1 : F)) ∈ events) :
    (readTerm names d traces e).hasFvar = false := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 195 ≠ 2) sent
    simp only [noFvMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [noFvNode, noFvTag, noFvBound, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      subst e
    · read_node 0 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasFvar]
    · read_node 2 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasFvar]
    · read_node 3 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.hasFvar]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      rcases literal_of_live live (start := 115) (natBit := 124) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term, ConLeche.Expr.hasFvar]
    · read_node 4 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 195) (message := [c 117]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 195) (message := [c 118]) (by decide)) rfl
      simp only [readTerm, total] at x y
      simp [readTerm, src, term, ConLeche.Expr.hasFvar, x, y]
    · read_node 5 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 195) (message := [c 117]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 195) (message := [c 118]) (by decide)) rfl
      simp only [readTerm, total] at x y
      simp [readTerm, src, term, ConLeche.Expr.hasFvar, x, y]
    · read_node 6 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 195) (message := [c 117]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 195) (message := [c 118]) (by decide)) rfl
      simp only [readTerm, total] at x y
      simp [readTerm, src, term, ConLeche.Expr.hasFvar, x, y]
    · read_node 7 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 195) (message := [c 117]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 195) (message := [c 118]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 195) (message := [c 119]) (by decide)) rfl
      simp only [readTerm, total] at x y z
      simp [readTerm, src, term, ConLeche.Expr.hasFvar, x, y, z]
    · read_node 8 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 195) (message := [c 119]) (by decide)) rfl
      simp only [readTerm, total] at x
      simp [readTerm, src, term, ConLeche.Expr.hasFvar, x]
    · have request := (live.expr (start := 22) (by decide)).fields
      have attr := (store.batch.unit_attributes store.expressions store.agrees request).2.1
      have zero := live.poly (e := c 28) (by decide)
      simp only [total] at zero
      rw [ConLeche.Expr.hasFvar_eq_false_iff, fvarRange_term, attr, zero]
      rfl

/-- All entries in the suffix of a checked NpScopeA request have a zero
bound-variable range and the specified free-variable range bound. -/
theorem npScopeA_of_request (store : Store key params pvs heights traces events d)
    (checked : checkScopeA key = true) (get : Arrays.checkGet key = true)
    (names : Names) {xs depth j : F} (sent : ((196, [xs, depth, j]), (1 : F)) ∈ events) :
    ∀ x ∈ (readTerms names d traces xs).drop j.val, x.bvarB = 0 ∧ x.fvarB ≤ depth.val := by
  induction rank : (readTerms names d traces xs).length - j.val using Nat.strong_induction_on
      generalizing xs j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 196 ≠ 2) sent
    simp only [scopeArrayMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [scopeArrayEnd, scopeArrayStep, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · obtain ⟨len, small⟩ := array_length store live (start := 121) (by decide)
      have diff := live.bound (s := splitAt 90 (.add (c 118) (.mul (c 125) (k (-1)))) 128) (by decide) live.live
      have le := le28 small diff (right := cell r.cur 118) (by simp only [splitAt, total]; grind)
      have stop : (readTerms names d traces (cell r.cur 121)).length ≤ (cell r.cur 118).val := by
        simpa only [List.length_map, len] using le
      simp [List.drop_eq_nil_of_le stop]
    · have getSent : ((8, [cell r.cur 130, cell r.cur 118, cell r.cur 121]), (1 : F)) ∈ events :=
        live.request (bus := 8) (message := [c 130, c 118, c 121]) (by decide)
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp (getTermAt store get names getSent)
      have next := valAddOne (live.natBound (col := 118) (by decide))
      have childSent : ((196, [cell r.cur 130, cell r.cur 115, 1 + cell r.cur 118]), (1 : F)) ∈ events :=
        live.request (bus := 196) (message := [c 130, c 115, .add (k 1) (c 118)]) (by decide)
      have shorter : (readTerms names d traces (cell r.cur 130)).length - (1 + cell r.cur 118).val <
          (readTerms names d traces (cell r.cur 130)).length - (cell r.cur 118).val := by rw [next]; omega
      have rest := ih _ (rank ▸ shorter) childSent rfl
      have request := (live.expr (start := 121) (by decide)).fields
      have attr := store.batch.unit_attributes store.expressions store.agrees request
      have zero := live.poly (e := c 126) (by decide)
      simp only [total] at zero
      obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr request
      have fields := fields_eq found
      simp only [List.cons.injEq, and_true] at fields
      have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
      rw [← fields.2.2.2.2.2.1] at bound
      have diff := live.bound (s := splitAt 91 (.add (c 115) (.mul (c 127) (k (-1)))) 137) (by decide) live.live
      have le := le28 bound diff (right := cell r.cur 115) (by simp only [splitAt, total]; grind)
      rw [List.drop_eq_getElem_cons inside, entry]
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · simp only [readTerm, ConLeche.Expr.bvarB_eq, CoreSoundness.boundedTerm,
          ConLeche.Expr.fvarB_eq, fvarRange_term, attr.1, attr.2.1, zero]
        exact ⟨rfl, le⟩
      · apply rest
        rwa [next]

end VLean.K.Nested.Occur
