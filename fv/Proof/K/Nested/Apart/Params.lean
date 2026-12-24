import Proof.K.Nested.Apart.Spines

/-! NpParamApart, NpParamsApart and NpKeyApart (buses 326, 325 and 324). -/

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

/-- One failing bound makes the four-way scope test false. -/
private theorem scope_fails {a b : ConLeche.Expr} {n : Nat}
    (h : a.bvarB ≠ 0 ∨ b.bvarB ≠ 0 ∨ n < a.fvarB ∨ n < b.fvarB) :
    (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ n) && decide (b.fvarB ≤ n)) = false := by
  rw [Bool.eq_false_iff]
  intro all
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at all
  omega

/-- Every NpParamApart request denotes apartness of a pair of class parameters. -/
theorem npParamApart_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {h depth a b : F} (sent : Unit events 326 [block, first, h, depth, a, b]) :
    ParamApartAt B.source B.stage B.params B.view H.absM H.pfvs depth.val
      (readE B d traces a) (readE B d traces b) := by
  have paramRows : checkParam key = true := by
    simp only [checkInventory, Bool.and_eq_true] at inventory
    exact inventory.1.1.1.1.1.1.1.2
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch paramRows (by decide : 326 ≠ 2) sent
  simp only [paramMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
    have left := bounds_at (B := B) store live (start := 118) (by decide)
    have right := bounds_at (B := B) store live (start := 127) (by decide)
  · have ne := Replace.reject_of_live live (bit := 152) (value := c 123) (by decide)
    exact .open_ (scope_fails (.inl (by rw [left.1]; exact fun z => ne (Fin.ext z))))
  · have ne := Replace.reject_of_live live (bit := 152) (value := c 132) (by decide)
    exact .open_ (scope_fails (.inr (.inl (by rw [right.1]; exact fun z => ne (Fin.ext z)))))
  · have table := (reads.header (live.request (bus := 223) (message := [c 136, c 160, c 193, c 166,
      c 226, c 200, c 143, c 173, c 220, c 207, c 153, c 186, c 213, c 179]) (by decide))).1
    have len := array_length (B := B) store live (start := 193) (by decide)
    simp only [total] at table
    rw [table] at len
    have lt := lt_at live (left := c 124) (right := c 197) (lo := 233) len.2 (by decide)
    exact .open_ (scope_fails (.inr (.inr (.inl (by rw [len.1, left.2.1]; exact lt)))))
  · have table := (reads.header (live.request (bus := 223) (message := [c 136, c 160, c 193, c 166,
      c 226, c 200, c 143, c 173, c 220, c 207, c 153, c 186, c 213, c 179]) (by decide))).1
    have len := array_length (B := B) store live (start := 193) (by decide)
    simp only [total] at table
    rw [table] at len
    have lt := lt_at live (left := c 133) (right := c 197) (lo := 235) len.2 (by decide)
    exact .open_ (scope_fails (.inr (.inr (.inr (by rw [len.1, right.2.1]; exact lt)))))
  · obtain ⟨table, holes, names, levels⟩ := reads.header (live.request (bus := 223)
      (message := [c 136, c 178, c 214, c 187, c 247, c 221, c 161, c 194, c 241, c 228, c 171,
        c 207, c 234, c 200]) (by decide))
    have len := array_length (B := B) store live (start := 214) (by decide)
    simp only [total] at table holes names levels
    rw [table] at len
    have leftFree := Infer.le_at live (left := c 124) (right := c 218) (lo := 272) left.2.2 (by decide)
    have rightFree := Infer.le_at live (left := c 133) (right := c 218) (lo := 274) right.2.2 (by decide)
    have leftClosed : cell r.cur 123 = 0 := live.poly (e := c 123) (by decide)
    have rightClosed : cell r.cur 132 = 0 := live.poly (e := c 132) (by decide)
    have ca := canon_of_request store checks reads.openers table
      (live.request (bus := 176) (message := [c 118, c 214, c 143]) (by decide))
    have cb := canon_of_request store checks reads.openers table
      (live.request (bus := 176) (message := [c 127, c 214, c 152]) (by decide))
    have xa := absM_of_request store checks ident names levels holes
      (live.request (bus := 180) (message := [c 143, c 207, c 241, c 247, c 254]) (by decide))
    have xb := absM_of_request store checks ident names levels holes
      (live.request (bus := 180) (message := [c 152, c 207, c 241, c 247, c 263]) (by decide))
    have apart := npApart_of_request store checks inventory reads ident
      (live.request (bus := 327) (message := [c 136, c 178, c 184, c 168, c 254, c 263]) (by decide))
    simp only [total] at ca cb xa xb apart
    rw [xa, xb, ca, cb] at apart
    refine .rigid ?_ ?_ ?_ ?_ apart
    · rw [left.1, leftClosed]; rfl
    · rw [right.1, rightClosed]; rfl
    · rw [left.2.1, len.1]; exact leftFree
    · rw [right.2.1, len.1]; exact rightFree

/-- Every NpParamsApart request denotes apartness of two parameter suffixes. -/
theorem npParamsApart_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {h depth xs ys j : F} (sent : Unit events 325 [block, first, h, depth, xs, ys, j]) :
    ParamsApartAt B.source B.stage B.params B.view H.absM H.pfvs depth.val
      ((readA B d traces xs).drop j.val) ((readA B d traces ys).drop j.val) := by
  have rows : checkParams key = true := by
    simp only [checkInventory, Bool.and_eq_true] at inventory
    exact inventory.1.1.1.1.1.1.1.1.2
  induction rank : h.val using Nat.strong_induction_on generalizing h j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch rows (by decide : 325 ≠ 2) sent
    simp only [paramsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
    · have left := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 127, c 169, c 118]) (by decide))
      have right := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 150, c 169, c 134]) (by decide))
      simp only [total] at left right
      unfold readA
      rw [left, right]
      exact .here (npParamApart_of_request store checks inventory reads ident
        (live.request (bus := 326) (message := [c 143, c 160, c 166, c 157, c 118, c 134]) (by decide)))
    · have left := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 127, c 169, c 118]) (by decide))
      have right := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 150, c 169, c 134]) (by decide))
      have lt := Infer.below_at live (child := 166) (parent := 163) (lo := 172)
        (by decide) (by decide) (by decide)
      have rest := ih _ (rank ▸ lt) (live.request (bus := 325)
        (message := [c 143, c 160, c 166, c 157, c 127, c 150, .add (k 1) (c 169)]) (by decide)) rfl
      simp only [total] at left right rest
      rw [valAddOne (live.natBound (col := 169) (by decide))] at rest
      unfold readA at rest ⊢
      rw [left, right]
      exact .skip (reads.pairLit (live.request (bus := 314)
        (message := [c 143, c 160, c 118, c 134]) (by decide))) rest
    · have len := array_length (B := B) store live (start := 118) (by decide)
      have le := Infer.le_at live (left := c 122) (right := c 157) (lo := 160) len.2 (by decide)
      have right := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 141, c 157, c 125]) (by decide))
      have stop := List.drop_eq_nil_of_le (len.1.trans_le le)
      simp only [total] at stop right
      rw [stop]
      unfold readA
      rw [right]
      exact .shortL
    · have len := array_length (B := B) store live (start := 141) (by decide)
      have le := Infer.le_at live (left := c 145) (right := c 157) (lo := 160) len.2 (by decide)
      have left := Infer.drop_cons store checks.infer.get B.names
        (live.request (bus := 8) (message := [c 127, c 157, c 118]) (by decide))
      have stop := List.drop_eq_nil_of_le (len.1.trans_le le)
      simp only [total] at stop left
      rw [stop]
      unfold readA
      rw [left]
      exact .shortR

private theorem val_add {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every NpKeyApart request denotes apartness of the requested key from the
class at the requested index of the certificate. -/
theorem npKeyApart_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first B H) (ident : Identity events d traces B digest)
    {i us ds : F} (sent : Unit events 324 [block, first, i, us, ds]) :
    ∃ M, H.classes[i.val]? = some M ∧
      KeyApartAt B.source B.stage B.params B.view H.shape H.formerTys M
        ((Arrays.readLevels traces us).map (level B.names)) (readA B d traces ds) := by
  have rows : checkKey key = true := by
    simp only [checkInventory, Bool.and_eq_true] at inventory
    exact inventory.1.1.1.1.1.1.1.1.1
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch rows (by decide : 324 ≠ 2) sent
  simp only [keyMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
  · obtain ⟨M, found, levels, _, _⟩ := reads.cls (live.request (bus := 232)
      (message := [c 118, c 135, c 125, c 147, c 178, c 171, c 193, c 190, c 184, c 187, c 138])
      (by decide))
    have result := code_eq_one (equivList_of_request (B := B) store checks
      (live.request (bus := 215) (message := [c 178, c 196, k 0, k 1]) (by decide)))
    simp only [total] at found levels result
    rw [levels] at result
    exact ⟨M, found, .inl result⟩
  · obtain ⟨M, found, levels, majorDs, openers⟩ := reads.cls (live.request (bus := 232)
      (message := [c 118, c 149, c 125, c 177, c 208, c 201, c 230, c 227, c 214, c 224, c 152])
      (by decide))
    have result := Substitution.code_eq_two (equivList_of_request (B := B) store checks
      (live.request (bus := 215) (message := [c 208, c 280, k 0, k 2]) (by decide)))
    obtain ⟨table, holes, _, _⟩ := reads.header (live.request (bus := 223)
      (message := [c 118, c 149, c 240, c 164, c 273, c 247, c 128, c 171, c 267, c 254, c 142,
        c 233, c 260, c 217]) (by decide))
    have apart := npParamsApart_of_request store checks inventory reads ident
      (live.request (bus := 325)
        (message := [c 118, c 149, c 161, .add (c 244) (c 277), c 201, c 135, k 0]) (by decide))
    have width := array_length (B := B) store live (start := 240) (by decide)
    have count := array_length (B := B) store live (start := 273) (by decide)
    simp only [total] at found levels majorDs result table holes apart
    rw [levels] at result
    rw [table] at width
    rw [holes] at count
    simp only [ConLeche.targetHoles, List.length_map, List.length_range] at count
    rw [val_add width.2 count.2, ← width.1, ← count.1, majorDs] at apart
    simp only [Fin.val_zero, List.drop_zero] at apart
    refine ⟨M, found, .inr ⟨result, ?_⟩⟩
    rw [openers]
    exact apart

end VLean.K.Nested.Apart
