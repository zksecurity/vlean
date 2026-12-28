import Proof.K.Nested.Iota.Rows

/-! `NpLvlEqL`, `NpAnnEq` and `NpAnnL`: the comparison of field domains up to
equivalent levels, and up to consumed annotations. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Core.Families.Nested.PublicCheck (indexNames AnnotationEqAt AnnotationListAt)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {sh : ConLeche.BlockShape} {pre large : Nat}
  {find : ConLeche.Name → Option ConLeche.ConstantInfo} {annotations : Nat → Option Nat}

/-- Two lists of one length whose entries are related from position `j` on. -/
def FromAt (related : ConLeche.Expr → ConLeche.Expr → Prop) (as bs : List ConLeche.Expr) (j : Nat) : Prop :=
  as.length = bs.length ∧ ∀ i x y, j ≤ i → as[i]? = some x → bs[i]? = some y → related x y

theorem FromAt.last {related : ConLeche.Expr → ConLeche.Expr → Prop} {as bs : List ConLeche.Expr} {j : Nat}
    (left : as.length = j) (right : bs.length = j) : FromAt related as bs j :=
  ⟨left.trans right.symm, fun i x _ le get _ => by
    have := (List.getElem?_eq_some_iff.mp get).1
    omega⟩

theorem FromAt.step {related : ConLeche.Expr → ConLeche.Expr → Prop} {as bs : List ConLeche.Expr} {j : Nat}
    {x y : ConLeche.Expr} (tail : FromAt related as bs (j + 1)) (left : as[j]? = some x) (right : bs[j]? = some y)
    (head : related x y) : FromAt related as bs j :=
  ⟨tail.1, fun i x' y' le hx hy => by
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · cases left.symm.trans hx
      cases right.symm.trans hy
      exact head
    · exact tail.2 i x' y' lt hx hy⟩

/-- The listed relation is con-leche's `listRel`. -/
theorem listRel_of_from (rel : ConLeche.Expr → ConLeche.Expr → Bool) :
    ∀ as bs : List ConLeche.Expr, FromAt (fun x y => rel x y = true) as bs 0 → ConLeche.listRel rel as bs = true
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)
  | x :: as, y :: bs, h => by
    simp only [ConLeche.listRel, Bool.and_eq_true]
    exact ⟨h.2 0 x y (Nat.le_refl _) rfl rfl, listRel_of_from rel as bs
      ⟨by simpa using h.1, fun i a b _ ha hb => h.2 (i + 1) a b (by omega) (by simpa using ha) (by simpa using hb)⟩⟩

/-- The next index of a row, when the index is a natural column. -/
theorem val_succ {x : F} (bound : x.val < 2 ^ 28) : (1 + x).val = x.val + 1 := by
  rw [val_add (by decide) bound]
  exact Nat.add_comm _ _

theorem npLvlEqL_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names)
    {b first as bs j : F} (sent : UnitRequest events 390 [b, first, as, bs, j]) :
    FromAt (fun x y => x.lvlEq y = true) (readTerms names d traces as) (readTerms names d traces bs) j.val := by
  induction rank : (readTerms names d traces as).length - j.val using Nat.strong_induction_on
    generalizing as bs j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus checked (rows := lvlMembers) (by simp [buses]))
        (by decide : 390 ≠ 2) sent
    simp only [lvlMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [cell r.cur 52, cell r.cur 66, cell r.cur 45, cell r.cur 59, cell r.cur 69] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have left : (readTerms names d traces (cell r.cur 45)).length = (cell r.cur 49).val :=
        (terms_length set names live (start := 45) (by decide)).1
      have right : (readTerms names d traces (cell r.cur 59)).length = (cell r.cur 63).val :=
        (terms_length set names live (start := 59) (by decide)).1
      rw [show cell r.cur 49 = cell r.cur 69 from live.column (col := 49) (rhs := c 69) (by decide)] at left
      rw [show cell r.cur 63 = cell r.cur 69 from live.column (col := 63) (rhs := c 69) (by decide)] at right
      exact .last left right
    · change [cell r.cur 70, cell r.cur 84, cell r.cur 54, cell r.cur 77, cell r.cur 87] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have next : (total params r (k 1 +ₑ c 87)).val = (cell r.cur 87).val + 1 :=
        val_succ (live.natBound (col := 87) (by decide))
      have left := look.get (live.request (bus := 8) (message := [c 54, c 87, c 45]) (by decide))
      have right := look.get (live.request (bus := 8) (message := [c 77, c 87, c 61]) (by decide))
      have same := look.lvlEq (live.request (bus := 219) (message := [c 45, c 61]) (by decide))
      simp only [total] at left right same
      have inside := (List.getElem?_eq_some_iff.mp left).1
      have tail := ih _ (by rw [← rank, next]; simp only [total]; omega)
        (live.request (bus := 390) (message := [c 70, c 84, c 54, c 77, (k 1 +ₑ c 87)]) (by decide)) rfl
      rw [next] at tail
      exact tail.step left right same

/-- The head of an annotation: a constant with one level. -/
theorem annotation_head (set : Setting key params pvs heights traces events d) (named : Named names)
    {m : LevelNorm.Member} {r : Frame} (live : Active params events m r) {start : Nat} {message : List Swirl.Expr}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : LevelNorm.eq m.selector (start+1) (k 3) ∈ m.zeros)
    (levels : LevelNorm.need m.selector 6 message ∈ m.reads) {t p q n s : F}
    (shape : message.map (total params r) = [cell r.cur (start+3), t, p, q, n, s]) (one : n = 1) :
    ∃ u, readTerm names d traces (cell r.cur start) =
      .const (indexNames.constant (d.slot (cell r.cur (start+2)))) [u] := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at set.store live record
  have tag := live.column tag
  have sent := live.request levels
  rw [shape] at sent
  have view : Arrays.View .level traces (cell r.cur (start+3)) t p q n :=
    Arrays.view set.store.batch set.store.arrays (tail := [s]) sent
  have single : (Arrays.readLevels traces (cell r.cur (start+3))).length = 1 := by
    simp only [Arrays.readLevels, List.length_map]
    rw [view.length, one]
    rfl
  obtain ⟨u, only⟩ := List.length_eq_one_iff.mp single
  simp only [total] at tag
  exact ⟨level names u, by
    simp [readTerm, decoded, construct, ht, hx, hy, tag, term, set.readLevels, only, named.constant]⟩

theorem app_term {start x y : F} (app : readExpr d traces start = .app (readExpr d traces x) (readExpr d traces y)) :
    readTerm names d traces start = .app (readTerm names d traces x) (readTerm names d traces y) := by
  simp only [readTerm, app, term]

theorem npAnnEq_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names) (named : Named names)
    {b first h s t : F} (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 391 [b, first, h, s, t]) :
    AnnotationEqAt annotations (readTerm names d traces s) (readTerm names d traces t) := by
  induction rank : h.val using Nat.strong_induction_on generalizing h s t with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus checked (rows := annMembers) (by simp [buses]))
        (by decide : 391 ≠ 2) sent
    simp only [annMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · change [cell r.cur 45, cell r.cur 61, cell r.cur 64, cell r.cur 67, cell r.cur 52] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      exact .levels _ _ (look.lvlEq (live.request (bus := 219) (message := [c 67, c 52]) (by decide)))
    · change [cell r.cur 54, cell r.cur 70, cell r.cur 73, cell r.cur 88, cell r.cur 61] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have below : (cell r.cur 76).val < (cell r.cur 73).val :=
        lt_at live (live.natBound (col := 76) (by decide)) (lo := 102) (hi := 103)
          (e := (k (-1) +ₑ c 73) +ₑ (c 76 *ₑ k (-1))) (by decide) (by simp only [total]; grind)
      have outer := app_term (names := names)
        (Compare.app_at set live (start := 61) (x := 79) (y := 45) (by decide) (by decide))
      obtain ⟨u, head⟩ := annotation_head set named live (start := 79)
        (message := [c 82, c 97, c 98, c 99, c 100, c 101]) (by decide) (by decide) (by decide) rfl
        (live.column (col := 100) (rhs := k 1) (by decide))
      have role := block.annotation
        (live.request (bus := 247) (message := [c 54, c 70, c 81, k 1]) (by decide))
      have inner := ih _ (rank ▸ below)
        (live.request (bus := 391) (message := [c 54, c 70, c 76, c 88, c 45]) (by decide)) rfl
      rw [outer, head]
      exact .unary _ _ _ _ role inner
    · change [cell r.cur 54, cell r.cur 79, cell r.cur 82, cell r.cur 97, cell r.cur 61] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have below : (cell r.cur 85).val < (cell r.cur 82).val :=
        lt_at live (live.natBound (col := 85) (by decide)) (lo := 120) (hi := 121)
          (e := (k (-1) +ₑ c 82) +ₑ (c 85 *ₑ k (-1))) (by decide) (by simp only [total]; grind)
      have outer := app_term (names := names)
        (Compare.app_at set live (start := 61) (x := 70) (y := 106) (by decide) (by decide))
      have middle := app_term (names := names)
        (Compare.app_at set live (start := 70) (x := 88) (y := 45) (by decide) (by decide))
      obtain ⟨u, head⟩ := annotation_head set named live (start := 88)
        (message := [c 91, c 115, c 116, c 117, c 118, c 119]) (by decide) (by decide) (by decide) rfl
        (live.column (col := 118) (rhs := k 1) (by decide))
      have role := block.annotation
        (live.request (bus := 247) (message := [c 54, c 79, c 90, k 2]) (by decide))
      have inner := ih _ (rank ▸ below)
        (live.request (bus := 391) (message := [c 54, c 79, c 85, c 97, c 45]) (by decide)) rfl
      rw [outer, middle, head]
      exact .binary _ _ _ _ _ role inner

theorem npAnnL_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names) (named : Named names)
    {b first as bs j : F} (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 392 [b, first, as, bs, j]) :
    FromAt (AnnotationEqAt annotations) (readTerms names d traces as) (readTerms names d traces bs) j.val := by
  induction rank : (readTerms names d traces as).length - j.val using Nat.strong_induction_on
    generalizing as bs j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus checked (rows := annListMembers) (by simp [buses]))
        (by decide : 392 ≠ 2) sent
    simp only [annListMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · change [cell r.cur 52, cell r.cur 66, cell r.cur 45, cell r.cur 59, cell r.cur 69] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have left : (readTerms names d traces (cell r.cur 45)).length = (cell r.cur 49).val :=
        (terms_length set names live (start := 45) (by decide)).1
      have right : (readTerms names d traces (cell r.cur 59)).length = (cell r.cur 63).val :=
        (terms_length set names live (start := 59) (by decide)).1
      rw [show cell r.cur 49 = cell r.cur 69 from live.column (col := 49) (rhs := c 69) (by decide)] at left
      rw [show cell r.cur 63 = cell r.cur 69 from live.column (col := 63) (rhs := c 69) (by decide)] at right
      exact .last left right
    · change [cell r.cur 70, cell r.cur 84, cell r.cur 54, cell r.cur 77, cell r.cur 90] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have next : (total params r (k 1 +ₑ c 90)).val = (cell r.cur 90).val + 1 :=
        val_succ (live.natBound (col := 90) (by decide))
      have left := look.get (live.request (bus := 8) (message := [c 54, c 90, c 45]) (by decide))
      have right := look.get (live.request (bus := 8) (message := [c 77, c 90, c 61]) (by decide))
      have same := npAnnEq_of_request set checked look named block
        (live.request (bus := 391) (message := [c 70, c 84, c 87, c 45, c 61]) (by decide))
      simp only [total] at left right same
      have inside := (List.getElem?_eq_some_iff.mp left).1
      have tail := ih _ (by rw [← rank, next]; simp only [total]; omega)
        (live.request (bus := 392) (message := [c 70, c 84, c 54, c 77, (k 1 +ₑ c 90)]) (by decide)) rfl
      rw [next] at tail
      exact tail.step left right same

theorem annotationList_of_from {as bs : List ConLeche.Expr} (every : FromAt (AnnotationEqAt annotations) as bs 0) :
    AnnotationListAt annotations as bs :=
  ⟨every.1, fun i x y => every.2 i x y (Nat.zero_le _)⟩

end VLean.K.Nested.Iota
