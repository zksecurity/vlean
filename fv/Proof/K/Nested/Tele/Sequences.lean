import Proof.K.Nested.Tele.Rows
import Proof.K.LevelMax.Records
import Proof.K.Judgment.Arithmetic.Bits
import ConLeche.Kernel.Inductives.StructParts

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request Active record)
open Judgment.Stuck (array_nil array_snoc)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open LevelNorm (Member)
open Judgment.Arithmetic (val_add_lt val_sub_le)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : Member} {r : Frame}

private theorem length_at (names : Names) (store : Store key params pvs heights traces events d)
    (h : Active params events m r) {start : Nat} (listed : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readTerms names d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have sent := h.record listed
  change ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
    cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]), (1 : F)) ∈ events at sent
  obtain ⟨len, bound, _⟩ :=
    Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent
  simpa only [readTerms, List.length_map] using And.intro len bound

theorem npBvarSeq_of_request (store : Store key params pvs heights traces events d)
    (checked : checkBvarSeq key = true) (names : Names)
    {xs top : F} (sent : ((205, [xs, top]), (1 : F)) ∈ events) :
    (readTerms names d traces xs).length ≤ top.val ∧
    readTerms names d traces xs = ((List.range (readTerms names d traces xs).length).map
      fun i => ConLeche.Expr.bvar (top.val - 1 - i)) := by
  induction length : (readTerms names d traces xs).length using Nat.strong_induction_on
      generalizing xs top with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 205 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl⟩ := payload
    · rw [← length]
      have nil := array_nil h store (start := 103) (by decide) (h.poly (e := c 104) (by decide))
      simp [readTerms, nil]
    · rw [← length]
      have snoc := congrArg (List.map (term names id)) <|
        array_snoc h store (start := 119) (prior := 100) (entry := 110)
          (by decide) (h.column (rhs := k 1) (by decide))
          (h.column (rhs := c 100) (by decide)) (h.column (rhs := c 110) (by decide))
      simp only [List.map_append, List.map_singleton] at snoc
      change readTerms names d traces (cell r.cur 119) =
        readTerms names d traces (cell r.cur 100) ++ [readTerm names d traces (cell r.cur 110)] at snoc
      have value := Shift.bvar_at (names := names) store h (start := 110) (index := bvarIndex)
        (by decide) (by decide) (by decide)
      obtain ⟨len, lenBound⟩ := length_at names store h (start := 119) (by decide)
      have diff := h.bound (s := ⟨c 97, bvarIndex, 126, 127⟩) (by decide) h.live
      have difference : total params r bvarIndex = cell r.cur 107 - cell r.cur 123 := by
        simp only [bvarIndex, total]
        grind
      have le := le28 lenBound diff difference
      rw [difference, val_sub_le le] at value
      have size : (readTerms names d traces (cell r.cur 119)).length =
          (readTerms names d traces (cell r.cur 100)).length + 1 := by
        simpa only [List.length_append, List.length_singleton] using congrArg List.length snoc
      have smaller : (readTerms names d traces (cell r.cur 100)).length <
          (readTerms names d traces (cell r.cur 119)).length := by rw [size]; omega
      have prev := (ih _ (length ▸ smaller)
        (h.request (message := [c 100, c 107]) (by decide)) rfl).2
      simp only [total] at prev
      refine ⟨len.trans_le le, ?_⟩
      rw [size, List.range_succ, List.map_append, List.map_singleton, snoc, value, ← len, size]
      have idx : (cell r.cur 107).val - ((readTerms names d traces (cell r.cur 100)).length + 1) =
          (cell r.cur 107).val - 1 - (readTerms names d traces (cell r.cur 100)).length := by omega
      rw [idx]
      exact congrArg (fun ys => ys ++ [_]) prev

theorem npFvarSeq_of_request (store : Store key params pvs heights traces events d)
    (checked : checkFvarSeq key = true) (levels : Levels.checkAir key = true)
    (readLevel : d.readLevel = Levels.read traces) (names : Names)
    {xs base : F} (sent : ((206, [xs, base]), (1 : F)) ∈ events) :
    readTerms names d traces xs = ((List.range (readTerms names d traces xs).length).map
      fun i => ConLeche.Expr.fvar (base.val + i) (.sort .zero)) := by
  induction length : (readTerms names d traces xs).length using Nat.strong_induction_on
      generalizing xs base with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 206 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl⟩ := payload
    · rw [← length]
      have nil := array_nil h store (start := 103) (by decide) (h.poly (e := c 104) (by decide))
      simp [readTerms, nil]
    · rw [← length]
      have snoc := congrArg (List.map (term names id)) <|
        array_snoc h store (start := 135) (prior := 110) (entry := 126)
          (by decide) (h.column (rhs := k 1) (by decide))
          (h.column (rhs := c 110) (by decide)) (h.column (rhs := c 126) (by decide))
      simp only [List.map_append, List.map_singleton] at snoc
      change readTerms names d traces (cell r.cur 135) =
        readTerms names d traces (cell r.cur 110) ++ [readTerm names d traces (cell r.cur 126)] at snoc
      have value := fvar_at names store h (start := 126) (type := 117) (index := fvarIndex)
        (by decide) (by decide) (by decide) (by decide)
      have level := LevelMax.record store.batch levels (h.record
        (bus := 4) (start := 103) (width := 7) (by decide))
      have zero := level.shape.isZero (h.poly (e := c 104) (by decide))
      obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store h (start := 117) (by decide)
      have sortTag := h.column (col := 118) (rhs := k 2) (by decide)
      have sortLevel := h.column (col := 119) (rhs := c 103) (by decide)
      have ty : readTerm names d traces (cell r.cur 117) = .sort .zero := by
        simp [readTerm, decoded, construct, ht, hx, sortTag, sortLevel, total,
          readLevel, zero, term, CoreSoundness.level]
      obtain ⟨len, lenBound⟩ := length_at names store h (start := 135) (by decide)
      change (cell r.cur 139).val < 2 ^ 28 at lenBound
      have baseBound := h.natBound (col := 100) (by decide)
      have size : (readTerms names d traces (cell r.cur 135)).length =
          (readTerms names d traces (cell r.cur 110)).length + 1 := by
        simpa only [List.length_append, List.length_singleton] using congrArg List.length snoc
      have smaller : (readTerms names d traces (cell r.cur 110)).length <
          (readTerms names d traces (cell r.cur 135)).length := by rw [size]; omega
      have prev := ih _ (length ▸ smaller)
        (h.request (message := [c 110, c 100]) (by decide)) rfl
      simp only [total] at prev
      have index : (total params r fvarIndex).val =
          (cell r.cur 100).val + (readTerms names d traces (cell r.cur 110)).length := by
        have field : total params r fvarIndex = cell r.cur 100 + cell r.cur 139 - 1 := by
          simp only [fvarIndex, total]
          grind
        have sum : (cell r.cur 100 + cell r.cur 139).val =
            (cell r.cur 100).val + (cell r.cur 139).val := val_add_lt (by omega)
        have positive : (1 : F).val ≤ (cell r.cur 100 + cell r.cur 139).val := by
          rw [sum, ← len, size]
          change 1 ≤ _
          omega
        rw [field, val_sub_le positive, sum, ← len, size]
        change _ + (_ + 1) - 1 = _
        omega
      rw [size, List.range_succ, List.map_append, List.map_singleton, snoc, value, index, ty]
      exact congrArg (fun ys => ys ++ [_]) prev

theorem npBvarSeq_structPsAt_of_request (store : Store key params pvs heights traces events d)
    (checked : checkBvarSeq key = true) (names : Names)
    {xs top : F} (sent : ((205, [xs, top]), (1 : F)) ∈ events) :
    let n := (readTerms names d traces xs).length
    readTerms names d traces xs = ConLeche.structPsAt (top.val - n) n := by
  obtain ⟨bound, seq⟩ := npBvarSeq_of_request store checked names sent
  dsimp only [ConLeche.structPsAt]
  rwa [Nat.sub_add_cancel bound]

theorem npFvarSeq_nestPhs_of_request (store : Store key params pvs heights traces events d)
    (checked : checkFvarSeq key = true) (levels : Levels.checkAir key = true)
    (readLevel : d.readLevel = Levels.read traces) (names : Names)
    {xs : F} (sent : ((206, [xs, 0]), (1 : F)) ∈ events) :
    readTerms names d traces xs = ConLeche.nestPhs (readTerms names d traces xs).length := by
  simpa only [ConLeche.nestPhs, show (0 : F).val = 0 from rfl, Nat.zero_add] using
    npFvarSeq_of_request store checked levels readLevel names sent

end VLean.K.Nested.Tele
