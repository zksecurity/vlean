import Proof.K.Nested.Close.Abs
import Proof.Families.NestedTelescope

set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Core.Families.Nested.PublicCheck (closeAt closeAt_lams closeAt_tele abstractPrefix_eq_range)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

local notation "atC" => cell r.cur

theorem arrayLength (store : Store key params pvs heights traces events d)
    (live : Active params events m r) (names : Names) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readTerms names d traces (atC start)).length = (atC (start+4)).val ∧
      (atC (start+4)).val < 2 ^ 28 := by
  have sent := live.record (bus := 5) (start := start) (width := 7) mem
  have view := Arrays.view (b := .expr) (id := atC start) (len := atC (start+4))
    store.batch store.arrays sent
  exact ⟨by simpa [readTerms, Arrays.readArray] using view.length, view.bound⟩

theorem getTerm (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (names : Names) {xs index x : F}
    (sent : ((8, [xs, index, x]), (1 : F)) ∈ events) :
    (readTerms names d traces xs)[index.val]? = some (readTerm names d traces x) := by
  have lookup := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))
  change (Arrays.readArray d traces xs)[index.val]? = some (readExpr d traces x) at lookup
  simp [readTerms, List.getElem?_map, lookup]

theorem drop_eq_cons {xs : List ConLeche.Expr} {j : Nat} {e : ConLeche.Expr}
    (entry : xs[j]? = some e) : xs.drop j = e :: xs.drop (j+1) := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp entry
  rw [List.drop_eq_getElem_cons inside, found]

private theorem pred_val {n : F} (bound : ((-1 : F) + n).val < 2 ^ 28) :
    ((-1 : F) + n).val + 1 = n.val := by
  have sum : (1 : F) + (-1 + n) = n := by grind
  have value := congrArg Fin.val sum
  rwa [valAddOne bound] at value

theorem npAbsPre_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPre key = true) (abs : checkAbs key = true) (range : Lift.checkRange key = true)
    (names : Names) {n cursor e out : F} (sent : ((171, [n, cursor, e, out]), (1 : F)) ∈ events) :
    readTerm names d traces out = ConLeche.Expr.abstractPrefix n.val cursor.val (readTerm names d traces e) := by
  induction rank : n.val using Nat.strong_induction_on generalizing n cursor e out with
  | ind _ ih =>
    obtain ⟨row, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 171 ≠ 2) sent
    simp only [preMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · change [(0 : F), cell r.cur 100, cell r.cur 103, cell r.cur 103] = [n, cursor, e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      rw [← rank]
      rfl
    · change [cell r.cur 121, cell r.cur 100, cell r.cur 103, cell r.cur 124] = [n, cursor, e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have bound := live.bound (s := Occur.splitAt 55 (.add (k (-1)) (c 121)) 133)
        (by decide) live.live
      have pred := pred_val (n := cell r.cur 121) bound
      have next := valAddOne (live.natBound (col := 100) (by decide))
      have step := npAbs1_of_request store abs names
        (live.request (bus := 170) (message := [c 103, .add (k (-1)) (c 121), c 100, c 112]) (by decide))
      have rest := ih ((-1 : F) + cell r.cur 121).val (by omega)
        (live.request (bus := 171) (message :=
          [.add (k (-1)) (c 121), .add (k 1) (c 100), c 112, c 124]) (by decide)) rfl
      simp only [AbsMeaning, total] at step rest
      rw [← rank, rest, next, step]
      conv_rhs => rw [← pred, ConLeche.Expr.abstractPrefix]
    · change [cell r.cur 112, cell r.cur 100, cell r.cur 103, cell r.cur 115] = [n, cursor, e, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      rw [← rank, abstractPrefix_eq_range]
      exact Lift.npRange_of_request store range names
        (live.request (bus := 418) (message := [c 103, k 0, c 112, c 100, c 115]) (by decide))

private theorem zeroSort (store : Store key params pvs heights traces events d)
    (levelStore : Levels.checkAir key = true) (readsLevel : d.readLevel = Levels.read traces)
    (names : Names) (live : Active params events dropStep r) :
    readTerm names d traces (atC 130) = .sort .zero := by
  obtain ⟨_, value, ht, hx, _, _⟩ := Apps.expr_at store live (start := 130) (by decide)
  have sortTag := live.column (col := 131) (rhs := k 2) (by decide)
  have zeroTag := live.poly (e := c 141) (by decide)
  have sent := live.request (bus := 4) (message := c 132 :: (List.range' 141 6).map c) (by decide)
  obtain ⟨_, balance, ext⟩ := store.batch.balance
  obtain ⟨row, _, payload, den⟩ := (Arrays.levels store.batch levelStore).lookup
    (id := atC 132) (fields := [atC 141, atC 142, atC 143, atC 144, atC 145, atC 146])
    store.batch.decoded store.batch.stores store.batch.evaluation balance ext sent
  have kind := (List.cons.inj payload).1.symm.trans zeroTag
  have zero : Levels.read traces (atC 132) = .zero := by
    cases den.constructor with
    | zero _ eq => exact eq
    | _ => grind
  simp [readTerm, value, construct, ht, hx, sortTag, total, readsLevel, zero, term, CoreSoundness.level]

theorem npDrop_of_request (store : Store key params pvs heights traces events d)
    (checked : checkDrop key = true) (inst : Shift.checkOne key = true)
    (levelStore : Levels.checkAir key = true) (readsLevel : d.readLevel = Levels.read traces)
    (names : Names) {e n out : F} (sent : ((169, [e, n, out]), (1 : F)) ∈ events) :
    readTerm names d traces out = ConLeche.Expr.dropVars n.val (readTerm names d traces e) := by
  induction rank : n.val using Nat.strong_induction_on generalizing e n out with
  | ind _ ih =>
    obtain ⟨row, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 169 ≠ 2) sent
    simp only [dropMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [cell r.cur 100, (0 : F), cell r.cur 100] = [e, n, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      rw [← rank]
      rfl
    · change [cell r.cur 100, cell r.cur 118, cell r.cur 121] = [e, n, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have bound := live.bound (s := Occur.splitAt 41 (.add (k (-1)) (c 118)) 139)
        (by decide) live.live
      have pred := pred_val (n := cell r.cur 118) bound
      have step := Shift.npInst1_of_request store inst names
        (live.request (bus := 165) (message := [c 100, c 130, k 0, c 109]) (by decide))
      have rest := ih ((-1 : F) + cell r.cur 118).val (by omega)
        (live.request (bus := 169) (message := [c 109, .add (k (-1)) (c 118), c 121]) (by decide)) rfl
      simp only [total] at step rest
      rw [← rank, rest, step, zeroSort store levelStore readsLevel names live]
      conv_rhs => rw [← pred, ConLeche.Expr.dropVars]
      rfl

private theorem closeNil_of_live (store : Store key params pvs heights traces events d)
    (range : Lift.checkRange key = true) (names : Names) (lams : Bool)
    (live : Active params events (closeNil lams) r) :
    let (ds, j, i, body, out) := if lams then (109, 119, 116, 100, 122) else (31, 41, 38, 22, 44)
    readTerm names d traces (atC out) = closeAt lams (atC i).val (atC j).val
      ((readTerms names d traces (atC ds)).drop (atC j).val) (readTerm names d traces (atC body)) := by
  cases lams
  · obtain ⟨len, bound⟩ := arrayLength store live names (start := 31) (by decide)
    have diff := live.bound (s := Occur.splitAt 5 (.add (.mul (c 35) (k (-1))) (c 41)) 53)
      (by decide) live.live
    have le := le28 bound diff (right := atC 41) (by simp only [Occur.splitAt, total]; grind)
    simp only [Bool.false_eq_true, ite_false]
    rw [List.drop_eq_nil_of_le (len.trans_le le), closeAt]
    exact Lift.npRange_of_request store range names
      (live.request (bus := 418) (message := [c 22, c 38, c 41, k 0, c 44]) (by decide))
  · obtain ⟨len, bound⟩ := arrayLength store live names (start := 109) (by decide)
    have diff := live.bound (s := Occur.splitAt 82 (.add (.mul (c 113) (k (-1))) (c 119)) 131)
      (by decide) live.live
    have le := le28 bound diff (right := atC 119) (by simp only [Occur.splitAt, total]; grind)
    simp only [ite_true]
    rw [List.drop_eq_nil_of_le (len.trans_le le), closeAt]
    exact Lift.npRange_of_request store range names
      (live.request (bus := 418) (message := [c 100, c 116, c 119, k 0, c 122]) (by decide))

theorem npClose_of_request (store : Store key params pvs heights traces events d)
    (lams : Bool) (checked : checkClose key lams = true) (get : Arrays.checkGet key = true)
    (range : Lift.checkRange key = true) (names : Names) {ds j i body out : F}
    (sent : ((closeBus lams, [ds, j, i, body, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      closeAt lams i.val j.val ((readTerms names d traces ds).drop j.val) (readTerm names d traces body) := by
  induction rank : ((readTerms names d traces ds).drop j.val).length using Nat.strong_induction_on
      generalizing ds j i body out with
  | ind _ ih =>
    obtain ⟨row, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by cases lams <;> decide) sent
    simp only [closeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · cases lams <;>
        (change [cell r.cur _, cell r.cur _, cell r.cur _, cell r.cur _, cell r.cur _] = [ds, j, i, body, out] at message
         simp only [List.cons.injEq, and_true] at message
         obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
         exact closeNil_of_live store range names _ live)
    · change [cell r.cur 31, cell r.cur 50, cell r.cur 38, cell r.cur 13, cell r.cur 53] = [ds, j, i, body, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have entry := getTerm store get names (xs := cell r.cur 31) (index := cell r.cur 50) (x := cell r.cur 22)
        (live.request (bus := 8) (message := [c 31, c 50, c 22]) (by cases lams <;> decide))
      have suffix := drop_eq_cons entry
      have next := valAddOne (live.natBound (col := 50) (by cases lams <;> decide))
      have smaller : ((readTerms names d traces (cell r.cur 31)).drop (1 + cell r.cur 50).val).length <
          ((readTerms names d traces (cell r.cur 31)).drop (cell r.cur 50).val).length := by
        rw [next, suffix]
        simp
      have inner := ih _ (rank ▸ smaller)
        (live.request (bus := closeBus lams) (message :=
          [c 31, .add (k 1) (c 50), c 38, c 13, c 41]) (by cases lams <;> decide)) rfl
      have domain := Lift.npRange_of_request store range names
        (live.request (bus := 418) (message := [c 22, c 38, c 50, k 0, c 4]) (by cases lams <;> decide))
      simp only [total] at inner domain
      rw [next] at inner
      obtain ⟨_, value, ht, hx, hy, _⟩ := Apps.expr_at store live (start := 53) (by cases lams <;> decide)
      have tag := live.column (col := 54) (rhs := k (if lams then 5 else 6))
        (by cases lams <;> decide)
      have x := live.column (col := 55) (rhs := c 4) (by cases lams <;> decide)
      have y := live.column (col := 56) (rhs := c 41) (by cases lams <;> decide)
      rw [suffix, closeAt]
      cases lams <;>
        simp [total] at tag x y <;>
        simp [construct, ht, hx, hy, tag, x, y] at value <;>
        simp only [readTerm] at inner domain ⊢ <;>
        rw [value] <;> simp [term, inner, domain]

end VLean.K.Nested.Close
