import Proof.K.Nested.Occur.Occurrence

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem array_length (store : Store key params pvs heights traces events d)
    {r : Frame} {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have sent := live.record (bus := 5) (start := start) (width := 7) mem
  have view := Arrays.view (b := .expr) (id := cell r.cur start) (len := cell r.cur (start+4))
    store.batch store.arrays sent
  exact ⟨by simpa [Arrays.readArray] using view.length, view.bound⟩

theorem getTermAt (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (names : Names) {xs j e : F}
    (sent : ((8, [xs, j, e]), (1 : F)) ∈ events) :
    (readTerms names d traces xs)[j.val]? = some (readTerm names d traces e) := by
  have lookup := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))
  change (Arrays.readArray d traces xs)[j.val]? = some (readExpr d traces e) at lookup
  simp [readTerms, List.getElem?_map, lookup]

/-- A unit NpOccAny request reads the occurrence disjunction on the suffix
of the checked expression array starting at the requested index. -/
theorem npOccAny_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOccAny key = true) (occ : checkOcc key = true) (get : Arrays.checkGet key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d traces))
    (names : Names) (injective : Function.Injective names.constant) {es xs lo hi j b : F}
    (sent : ((182, [es, xs, lo, hi, j, b]), (1 : F)) ∈ events) :
    b = bit (((readTerms names d traces es).drop j.val).any
      (ConLeche.Expr.nestOcc (readNames names d traces xs) lo.val hi.val)) := by
  induction rank : (readTerms names d traces es).length - j.val using Nat.strong_induction_on
      generalizing es j b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 182 ≠ 2) sent
    simp only [occAnyMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [occAnyEnd, occAnyStep, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · obtain ⟨len, small⟩ := array_length store live (start := 131) (by decide)
      have diff := live.bound (s := splitAt 10 (.add (c 118) (.mul (c 135) (k (-1)))) 138) (by decide) live.live
      have le := le28 small diff (right := cell r.cur 118) (by simp only [splitAt, total]; grind)
      have stop : (readTerms names d traces (cell r.cur 131)).length ≤ (cell r.cur 118).val := by
        simpa only [List.length_map, len] using le
      rw [List.drop_eq_nil_of_le stop]
      rfl
    · have getSent : ((8, [cell r.cur 149, cell r.cur 136, cell r.cur 124]), (1 : F)) ∈ events :=
        live.request (bus := 8) (message := [c 149, c 136, c 124]) (by decide)
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp (getTermAt store get names getSent)
      have next := valAddOne (live.natBound (col := 136) (by decide))
      have childSent : ((182, [cell r.cur 149, cell r.cur 142, cell r.cur 139, cell r.cur 133,
          1 + cell r.cur 136, cell r.cur 118]), (1 : F)) ∈ events :=
        live.request (bus := 182) (message := [c 149, c 142, c 139, c 133, .add (k 1) (c 136), c 118]) (by decide)
      have shorter : (readTerms names d traces (cell r.cur 149)).length - (1 + cell r.cur 136).val <
          (readTerms names d traces (cell r.cur 149)).length - (cell r.cur 136).val := by rw [next]; omega
      have rest := ih _ (rank ▸ shorter) childSent rfl
      rw [next] at rest
      have head := npOcc_of_request store occ members names injective
        (live.request (bus := 181) (message := occMessage 124 142 139 133 (c 115)) (by decide))
      rw [List.drop_eq_getElem_cons inside, entry, List.any_cons]
      exact or2_of_live live (product := 156) (fun _ hz => hz) head rest

/-- A unit NpPiDomsOcc request reads occurrence in the requested number of
leading Pi domains. The circuit supplies the predecessor through a positive
count guard on every recursive Pi row. -/
theorem npPiDomsOcc_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPiDomsOcc key = true) (occ : checkOcc key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d traces))
    (names : Names) (injective : Function.Injective names.constant) {e xs lo hi n b : F}
    (sent : ((185, [e, xs, lo, hi, n, b]), (1 : F)) ∈ events) :
    b = bit (ConLeche.Expr.piDomsOcc (readNames names d traces xs) lo.val hi.val n.val
      (readTerm names d traces e)) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e n b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 185 ≠ 2) sent
    simp only [piDomsOccMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      simp only [piDomsOccZero, piDomsOccPi, piDomsOccShort, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · rfl
    · read_node 6 at 124 with store, live as src
      have gap := live.bound (s := splitAt 23 (.add (k (-1)) (c 139)) 149) (by decide) live.live
      have algebra : (-1 : F) + cell r.cur 139 = cell r.cur 139 - 1 := by grind
      have positive := le28 (by decide : (1 : F).val < 2 ^ 28) gap
        (by simpa only [splitAt, total] using algebra)
      have pred : ((-1 : F) + cell r.cur 139).val = (cell r.cur 139).val - 1 := by
        rw [algebra, Fin.sub_val_of_le positive]
        rfl
      have head := npOcc_of_request store occ members names injective
        (live.request (bus := 181) (message := occMessage 126 142 136 133 (c 115)) (by decide))
      have rest := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 185)
          (message := [c 127, c 142, c 136, c 133, .add (k (-1)) (c 139), c 118]) (by decide)) rfl
      simp only [total] at head rest
      rw [pred] at rest
      have count : (cell r.cur 139).val = (cell r.cur 139).val - 1 + 1 := by
        change 1 ≤ (cell r.cur 139).val at positive
        omega
      have out := or2_of_live live (product := 151) (fun z hz => by simp [piDomsOccPi, member]; tauto) head rest
      rw [out]
      conv_rhs => rw [count]
      simp only [readTerm, src, term, ConLeche.Expr.piDomsOcc]
    · have no := excluded_of_live live (start := 115) (flag := 142) (tag := 6) (fun _ h => h)
      obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      simp only [construct, ht] at src
      split at src
      all_goals
        first
        | (simp only [readTerm, src, term, Core.Primitive.Literal.expr]
           cases (cell r.cur 130).val <;> rfl)
        | exact (no (Fin.ext (by assumption))).elim

end VLean.K.Nested.Occur
