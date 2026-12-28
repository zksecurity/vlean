import Proof.K.Nested.Shift.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Shift
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open CoreSoundness (Names term)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Meaning needed from bus 197 (NpTake) at the unit prefix request. -/
def TakeReads (events : List Event) (readArray : F → List VLean.Expr) : Prop :=
  ∀ {xs n p : F}, ((197, [xs, n, p]), (1 : F)) ∈ events →
    readArray p = (readArray xs).take n.val

/-- Meaning needed from bus 108 (ArrayReverse) at the free-variable shortcut. -/
def ReverseReads (events : List Event) (readArray : F → List VLean.Expr) : Prop :=
  ∀ {xs vs : F}, ((108, [xs, vs]), (1 : F)) ∈ events →
    readArray vs = (readArray xs).reverse

/-- The two auxiliary meanings hold together on real-shaped requests
with a nonempty prefix and a reversal that changes the order. -/
theorem auxiliary_reads_satisfiable :
    ∃ (events : List Event) (readArray : F → List VLean.Expr),
      ((108, [1, 2]), (1 : F)) ∈ events ∧ ((197, [2, 1, 3]), (1 : F)) ∈ events ∧
      TakeReads events readArray ∧ ReverseReads events readArray := by
  refine ⟨[((108, [1, 2]), 1), ((197, [2, 1, 3]), 1)], fun i =>
    if i = 1 then [.bvar 0, .sort .zero] else
    if i = 2 then [.sort .zero, .bvar 0] else [.sort .zero],
    by decide, by decide, ?_, ?_⟩
  · intro xs n p sent
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨bus, _⟩, _⟩ | ⟨⟨_, rfl, rfl, rfl, _⟩, _⟩
    · exact (by decide : 197 ≠ 108) bus |>.elim
    · rfl
  · intro xs vs sent
    simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
    rcases sent with ⟨⟨_, rfl, rfl, _⟩, _⟩ | ⟨⟨bus, _⟩, _⟩
    · rfl
    · exact (by decide : 108 ≠ 197) bus |>.elim

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {names : Names}

local notation "atC" => cell r.cur

theorem oneEq_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events oneEq r) :
    Meaning .one names d traces (atC 20) (atC 29) (atC 17) (atC 29) := by
  have src := bvar_at (names := names) store live (start := 20) (index := c 17)
    (by decide) (by decide) (by decide)
  change readTerm names d traces (atC 29) =
    (readTerm names d traces (atC 20)).instantiate1 (readTerm names d traces (atC 29)) (atC 17).val
  rw [src]
  simp [total, ConLeche.Expr.instantiate1]

theorem oneGt_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events oneGt r) :
    Meaning .one names d traces (atC 103) (atC 124) (atC 100) (atC 115) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  have out := bvar_at (names := names) store live (start := 115) (index := .add (k (-1)) (c 112))
    (by decide) (by decide) (by decide)
  have diff := live.bound (s := oneGtSite.split (.add (.add (k (-1)) (.mul (c 100) (k (-1)))) (c 112)) 133)
    (by decide) live.live
  have lt := Instantiation.lt_of_split (live.natBound (col := 100) (by decide)) diff (right := atC 112)
    (by simp only [Site.split, total]; grind)
  have pred : (total params r (.add (k (-1)) (c 112))).val = (atC 112).val - 1 := by
    have eq : (-1 : F) + atC 112 = atC 112 - 1 := by grind
    simp only [total, eq]
    exact Fin.sub_val_of_le (by change 1 ≤ (atC 112).val; omega)
  change readTerm names d traces (atC 115) =
    (readTerm names d traces (atC 103)).instantiate1 (readTerm names d traces (atC 124)) (atC 100).val
  rw [src, out, pred]
  simp [total, ConLeche.Expr.instantiate1, lt, Nat.ne_of_gt lt]

private theorem offset_vals {s : Site} {j : Nat} {lo : Nat} {zeros : List Swirl.Expr}
    {reads : List Interaction} {upper : Swirl.Expr}
    (live : Active params events (listVar s j lo zeros reads upper) r) :
    (atC s.depth).val ≤ (atC j).val ∧
    (total params r (offset s j)).val = (atC j).val - (atC s.depth).val := by
  have diff := live.bound (s := s.split (offset s j) lo) (by simp [listVar, Site.member]) live.live
  have eq : total params r (offset s j) = atC j - atC s.depth := by
    simp only [offset, total]
    grind
  have le := le28 (live.natBound (col := s.depth) (by simp [listVar, Site.member])) diff eq
  exact ⟨le, eq ▸ Fin.sub_val_of_le le⟩

private theorem fromEnd_vals {s : Site} {j len lo : Nat} {zeros : List Swirl.Expr}
    {reads : List Interaction}
    (live : Active params events (listVar s j lo zeros reads (fromEnd s j len)) r) :
    (atC j).val - (atC s.depth).val < (atC len).val ∧
    (total params r (fromEnd s j len)).val =
      (atC len).val - 1 - ((atC j).val - (atC s.depth).val) := by
  have low := live.bound (s := s.split (offset s j) lo) (by simp [listVar, Site.member]) live.live
  have high := live.bound (s := s.split (fromEnd s j len) (lo+2))
    (by simp [listVar, Site.member]) live.live
  have eq : total params r (fromEnd s j len) = atC len - total params r (offset s j) - 1 := by
    simp only [fromEnd, offset, total]
    grind
  have lt : (total params r (offset s j)).val < (atC len).val :=
    Instantiation.lt_of_split low high eq
  have offLe : (total params r (offset s j)).val ≤ (atC len).val := Nat.le_of_lt lt
  rw [(offset_vals live).2] at lt
  have le : (atC len - total params r (offset s j)).val ≥ 1 := by
    rw [Fin.sub_val_of_le offLe, (offset_vals live).2]
    omega
  refine ⟨lt, ?_⟩
  rw [eq, Fin.sub_val_of_le le, Fin.sub_val_of_le offLe,
    (offset_vals live).2]
  omega

private theorem arrayView (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (Arrays.readArray d traces (atC start)).length = (atC (start+4)).val ∧
      (atC (start+4)).val < 2 ^ 28 := by
  have recordRead := live.record (bus := 5) (start := start) (width := 7) mem
  have view := Arrays.view (b := .expr) (id := atC start) (len := atC (start+4))
    store.batch store.arrays recordRead
  exact ⟨by simpa [Arrays.readArray] using view.length, view.bound⟩

theorem listHigh_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events listHigh r) :
    Meaning .list names d traces (atC 103) (atC 124) (atC 100) (atC 115) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  have out := bvar_at (names := names) store live (start := 115)
    (index := .add (c 112) (.mul (c 128) (k (-1)))) (by decide) (by decide) (by decide)
  obtain ⟨cutoff, val⟩ := offset_vals (show Active params events
    (listVar highSite 112 131 _ _ _) r from live)
  obtain ⟨len, bounded⟩ := arrayView store live (start := 124) (by decide)
  have diff := live.bound (s := highSite.split (.add (offset highSite 112) (.mul (c 128) (k (-1)))) 133)
    (by decide) live.live
  have outside := le28 bounded diff (right := total params r (offset highSite 112))
    (by simp only [Site.split, total]; grind)
  rw [val] at outside
  change (atC 128).val ≤ (atC 112).val - (atC 100).val at outside
  change (atC 100).val ≤ (atC 112).val at cutoff
  have index : (total params r (.add (c 112) (.mul (c 128) (k (-1))))).val =
      (atC 112).val - (atC 128).val := by
    have eq : atC 112 + atC 128 * -1 = atC 112 - atC 128 := by grind
    simp only [total, eq]
    exact Fin.sub_val_of_le (by omega)
  change readTerm names d traces (atC 115) =
    (readTerm names d traces (atC 103)).instantiateList (readTerms names d traces (atC 124)) (atC 100).val
  change readTerm names d traces (atC 103) = .bvar (atC 112).val at src
  rw [src, out, index]
  simp only [ConLeche.Expr.instantiateList, List.length_map, len,
    Nat.not_lt_of_ge cutoff, Nat.not_lt_of_ge outside, ite_false, dite_false]

private theorem getAt (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) {array index entry : F}
    (sent : ((8, [array, index, entry]), (1 : F)) ∈ events) :
    (readTerms names d traces array)[index.val]? = some (readTerm names d traces entry) := by
  have lookup := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))
  change (Arrays.readArray d traces array)[index.val]? = some (readExpr d traces entry) at lookup
  simp [readTerms, List.getElem?_map, lookup]

private theorem instantiateList_bvar_hit {j depth : Nat} {xs : List ConLeche.Expr}
    {x : ConLeche.Expr} (cutoff : depth ≤ j) (lookup : xs[j - depth]? = some x) :
    (ConLeche.Expr.bvar j).instantiateList xs depth = x.instantiateList (xs.take (j-depth)) depth := by
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp lookup
  simp [ConLeche.Expr.instantiateList, Nat.not_lt_of_ge cutoff, inside, entry]

theorem listHit_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (takeReads : TakeReads events (Arrays.readArray d traces))
    (live : Active params events listHit r)
    (rec : ∀ {x p depth out : F}, (Arrays.readArray d traces p).length <
        (Arrays.readArray d traces (atC 131)).length →
      Request .list events x p depth out → Meaning .list names d traces x p depth out) :
    Meaning .list names d traces (atC 103) (atC 131) (atC 100) (atC 115) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  obtain ⟨cutoff, val⟩ := offset_vals (show Active params events
    (listVar hitSite 112 147 _ _ _) r from live)
  obtain ⟨inside, _⟩ := fromEnd_vals (show Active params events
    (listVar hitSite 112 147 _ _ (fromEnd hitSite 112 135)) r from live)
  have len := (arrayView store live (start := 131) (by decide)).1
  change (atC 100).val ≤ (atC 112).val at cutoff
  change (atC 112).val - (atC 100).val < (atC 135).val at inside
  change (Arrays.readArray d traces (atC 131)).length = (atC 135).val at len
  let index := total params r (offset hitSite 112)
  change index.val = (atC 112).val - (atC 100).val at val
  have taken := takeReads (xs := atC 131) (n := index) (p := atC 124)
    (live.request (bus := 197) (message := [c 131, offset hitSite 112, c 124]) (by decide))
  have entry := getAt (names := names) store get (array := atC 131) (index := index) (entry := atC 138)
    (live.request (bus := 8) (message := [c 131, offset hitSite 112, c 138]) (by decide))
  have child := rec (x := atC 138) (p := atC 124) (depth := atC 100) (out := atC 115)
    (by rw [taken, List.length_take, len]; rw [val]; omega)
    (live.request (bus := 166) (message := [c 138, c 124, c 100, c 115]) (by decide))
  have takeTerm : readTerms names d traces (atC 124) =
      (readTerms names d traces (atC 131)).take ((atC 112).val - (atC 100).val) := by
    simp only [readTerms, taken, List.map_take]
    rw [val]
  rw [val] at entry
  change readTerm names d traces (atC 103) = .bvar (atC 112).val at src
  change readTerm names d traces (atC 115) =
    (readTerm names d traces (atC 103)).instantiateList (readTerms names d traces (atC 131)) (atC 100).val
  rw [src, instantiateList_bvar_hit cutoff entry, ← takeTerm]
  exact child

theorem listFvHit_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (reverseReads : ReverseReads events (Arrays.readArray d traces))
    (live : Active params events listFvHit r) :
    Meaning .list names d traces (atC 10) (atC 31) (atC 7) (atC 22) := by
  have src := bvar_at (names := names) store live (start := 10) (index := c 19)
    (by decide) (by decide) (by decide)
  obtain ⟨cutoff, _⟩ := offset_vals (show Active params events
    (listVar fvHitSite 19 45 _ _ _) r from live)
  obtain ⟨inside, val⟩ := fromEnd_vals (show Active params events
    (listVar fvHitSite 19 45 _ _ (fromEnd fvHitSite 19 42)) r from live)
  change (atC 7).val ≤ (atC 19).val at cutoff
  change (atC 19).val - (atC 7).val < (atC 42).val at inside
  change (total params r (fromEnd fvHitSite 19 42)).val =
    (atC 42).val - 1 - ((atC 19).val - (atC 7).val) at val
  have len := (arrayView store live (start := 38) (by decide)).1
  have reverse := reverseReads (xs := atC 38) (vs := atC 31)
    (live.request (bus := 108) (message := [c 38, c 31]) (by decide))
  have atReverse : readTerms names d traces (atC 31) =
      (readTerms names d traces (atC 38)).reverse := by simp [readTerms, reverse]
  have entry := getAt (names := names) store get (array := atC 38)
    (index := total params r (fromEnd fvHitSite 19 42)) (entry := atC 22)
    (live.request (bus := 8) (message := [c 38, fromEnd fvHitSite 19 42, c 22]) (by decide))
  have mappedLen : (readTerms names d traces (atC 38)).length = (atC 42).val := by
    simpa [readTerms] using len
  have atForward : (readTerms names d traces (atC 31))[(atC 19).val - (atC 7).val]? =
      some (readTerm names d traces (atC 22)) := by
    rw [atReverse, List.getElem?_reverse (mappedLen.symm ▸ inside), mappedLen, ← val]
    exact entry
  obtain ⟨row, out, ht, _, _, _⟩ := Apps.expr_at store live (start := 22) (by decide)
  have tag := live.column (col := 23) (rhs := k 1) (by decide)
  simp only [total] at tag
  simp [construct, ht, tag] at out
  change readTerm names d traces (atC 22) =
    (readTerm names d traces (atC 10)).instantiateList (readTerms names d traces (atC 31)) (atC 7).val
  change readTerm names d traces (atC 10) = .bvar (atC 19).val at src
  rw [src, instantiateList_bvar_hit cutoff atForward]
  simp [readTerm, out, term, ConLeche.Expr.instantiateList]

end VLean.K.Nested.Shift
