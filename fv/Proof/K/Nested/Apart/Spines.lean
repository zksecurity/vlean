import Proof.K.Nested.Apart.Pairs

/-! NpApart and NpApartArgs (buses 327 and 328). The two buses call each other
at strictly smaller heights, so both conclusions are proved together by
induction on the natural value of the requested height. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Infer (Bundle Unit readE readA)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F}

abbrev AtMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (depth x y : F) : Prop :=
  ApartAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y)

abbrev ArgsMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (depth xs ys j : F) : Prop :=
  ApartArgsAt B.source B.stage B.params B.view depth.val
    ((readA B d traces xs).drop j.val) ((readA B d traces ys).drop j.val)

/-- Both conclusions at one height. -/
structure AtHeight (events : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first h : F) : Prop where
  terms : ∀ {depth x y : F}, Unit events 327 [block, first, h, depth, x, y] →
    AtMeaning B d traces depth x y
  args : ∀ {depth xs ys j : F}, Unit events 328 [block, first, h, depth, xs, ys, j] →
    ArgsMeaning B d traces depth xs ys j

private theorem at_step
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest) {h : F}
    (below : ∀ {h' : F}, h'.val < h.val → AtHeight events B d traces block first h')
    {depth x y : F} (sent : Unit events 327 [block, first, h, depth, x, y]) :
    AtMeaning B d traces depth x y := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, atRows⟩, _⟩, pair⟩, heads⟩, data⟩, direct⟩, inert⟩ := inventory
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch atRows (by decide : 327 ≠ 2) sent
  simp only [atMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · exact .direct
      (npApartPair_of_request store checks pair inert reads ident
        (live.request (bus := 329) (message := [c 118, c 128, c 125, c 134, c 143]) (by decide)))
      (npDirect_of_request store checks direct ident.slots
        (live.request (bus := 332) (message := [c 134, c 143]) (by decide)))
  · have left := spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 146, c 128, c 155]) (by decide))
    have right := spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 162, c 128, c 171]) (by decide))
    have same : cell r.cur 159 = cell r.cur 175 := live.column (col := 159) (rhs := c 175) (by decide)
    have lengths := (array_length (B := B) store live (start := 155) (by decide)).1.trans
      ((congrArg Fin.val same).trans (array_length (B := B) store live (start := 171) (by decide)).1.symm)
    have lt := Infer.below_at live (child := 143) (parent := 140) (lo := 178)
      (by decide) (by decide) (by decide)
    have args := (below lt).args
      (live.request (bus := 328) (message := [c 118, c 137, c 143, c 125, c 155, c 171, k 0]) (by decide))
    simp only [ArgsMeaning, total, Fin.val_zero, List.drop_zero] at args
    refine .spine
      (npApartPair_of_request store checks pair inert reads ident
        (live.request (bus := 329) (message := [c 118, c 137, c 125, c 146, c 162]) (by decide)))
      (left.1.trans right.1.symm) ?_ ?_
    · exact (congrArg List.length left.2).trans (lengths.trans (congrArg List.length right.2).symm)
    · have l : (readE B d traces (cell r.cur 146)).getAppArgs = _ := left.2
      have q : (readE B d traces (cell r.cur 162)).getAppArgs = _ := right.2
      rw [l, q]
      exact args
  · have left := spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 152, c 128, c 161]) (by decide))
    have right := spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 168, c 140, c 177]) (by decide))
    have same : cell r.cur 165 = cell r.cur 181 := live.column (col := 165) (rhs := c 181) (by decide)
    have lengths := (array_length (B := B) store live (start := 161) (by decide)).1.trans
      ((congrArg Fin.val same).trans (array_length (B := B) store live (start := 177) (by decide)).1.symm)
    have pairs := npApartPair_of_request store checks pair inert reads ident
      (live.request (bus := 329) (message := [c 118, c 137, c 125, c 152, c 168]) (by decide))
    have atoms := npApartHeads_of_request store checks heads inert direct data reads ident
      (live.request (bus := 330) (message := [c 118, c 137, c 125, c 128, c 140]) (by decide))
    have counts := (congrArg List.length left.2).trans
      (lengths.trans (congrArg List.length right.2).symm)
    have x := app_at (B := B) store live (start := 152) (by decide) (by decide)
    have y := app_at (B := B) store live (start := 168) (by decide) (by decide)
    rw [← left.1, ← right.1] at atoms
    simp only [total] at pairs atoms counts
    unfold AtMeaning
    rw [x, y] at pairs atoms counts ⊢
    exact .heads pairs counts atoms

private theorem args_step
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkArgs key = true)
    (reads : Reads events d traces block first B H) {h : F}
    (below : ∀ {h' : F}, h'.val < h.val → AtHeight events B d traces block first h')
    {depth xs ys j : F} (sent : Unit events 328 [block, first, h, depth, xs, ys, j]) :
    ArgsMeaning B d traces depth xs ys j := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 328 ≠ 2) sent
  simp only [argsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
    have left := Infer.drop_cons store checks.infer.get B.names
      (live.request (bus := 8) (message := [c 127, c 169, c 118]) (by decide))
    have right := Infer.drop_cons store checks.infer.get B.names
      (live.request (bus := 8) (message := [c 150, c 169, c 134]) (by decide))
    have lt := Infer.below_at live (child := 166) (parent := 163) (lo := 172)
      (by decide) (by decide) (by decide)
    simp only [total] at left right
    unfold ArgsMeaning readA
    rw [left, right]
  · exact .here ((below lt).terms
      (live.request (bus := 327) (message := [c 143, c 160, c 166, c 157, c 118, c 134]) (by decide)))
  · have rest := (below lt).args
      (live.request (bus := 328)
        (message := [c 143, c 160, c 166, c 157, c 127, c 150, .add (k 1) (c 169)]) (by decide))
    simp only [ArgsMeaning, total] at rest
    rw [valAddOne (live.natBound (col := 169) (by decide))] at rest
    exact .skip (reads.levelShape (live.request (bus := 266) (message := [c 118, c 134]) (by decide))) rest

theorem readsAtHeight
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest) {h : F} :
    AtHeight events B d traces block first h := by
  have argRows : checkArgs key = true := by
    simp only [checkInventory, Bool.and_eq_true] at inventory
    exact inventory.1.1.1.1.1.2
  induction rank : h.val using Nat.strong_induction_on generalizing h with
  | ind _ ih =>
    have below : ∀ {h' : F}, h'.val < h.val → AtHeight events B d traces block first h' :=
      fun lt => ih _ (rank ▸ lt) rfl
    exact ⟨at_step store checks inventory reads ident below, args_step store checks argRows reads below⟩

/-- Every NpApart request denotes rigid apartness of the two decoded terms. -/
theorem npApart_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {h depth x y : F} (sent : Unit events 327 [block, first, h, depth, x, y]) :
    ApartAt B.source B.stage B.params B.view depth.val (readE B d traces x) (readE B d traces y) :=
  (readsAtHeight store checks inventory reads ident).terms sent

/-- Every NpApartArgs request denotes apartness of the two array suffixes. -/
theorem npApartArgs_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {h depth xs ys j : F} (sent : Unit events 328 [block, first, h, depth, xs, ys, j]) :
    ApartArgsAt B.source B.stage B.params B.view depth.val
      ((readA B d traces xs).drop j.val) ((readA B d traces ys).drop j.val) :=
  (readsAtHeight store checks inventory reads ident).args sent

end VLean.K.Nested.Apart
