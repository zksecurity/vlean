import Proof.K.Nested.Generator.Premises

/-! The scans of the tables: the minor premise slots of a constructor (buses
352 and 353), the inductive hypotheses of a field (bus 354), the constructor of
a class by name (bus 364) and the first recursor of a class (buses 366 and
367). A scan which counts carries its count and one hit, and a scan which
searches fails on every entry it passes. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert}

/-! ## Minor premise slots -/

/-- The slot test of `classMinorSlot`. -/
def minorHit (slots : List ConLeche.ClassSlot) (i : Nat) (ctor : ConLeche.Name) (s : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  match slots[s]? with
  | some (.minor i' ctor' ihs) => if i' == i && ctor' == ctor then some (s, ihs) else none
  | _ => none

def minorHits (slots : List ConLeche.ClassSlot) (i : Nat) (ctor : ConLeche.Name) (s : Nat) :
    List (Nat × List (Nat × Nat)) :=
  (List.range s).filterMap (minorHit slots i ctor)

theorem minorHits_succ (slots : List ConLeche.ClassSlot) (i : Nat) (ctor : ConLeche.Name) (s : Nat) :
    minorHits slots i ctor (s + 1) = minorHits slots i ctor s ++ (minorHit slots i ctor s).toList := by
  unfold minorHits
  rw [List.range_succ, List.filterMap_append]
  cases h : minorHit slots i ctor s <;> simp [h]

theorem classMinorSlot_eq {rd : ConLeche.ClassRead} {i : Nat} {ctor : ConLeche.Name}
    {x : Nat × List (Nat × Nat)} (one : minorHits rd.slots i ctor rd.slots.length = [x]) :
    ConLeche.classMinorSlot (m := Except ConLeche.CheckError) rd i ctor = .ok x := by
  unfold ConLeche.classMinorSlot
  generalize hits : List.filterMap _ _ = xs
  obtain rfl : xs = [x] := hits.symm.trans one
  rfl

/-- `NpMinorScan`: the slots below `s` hold `hits` minor premises of the
constructor, and the last of them is `at_`. -/
def ScanAt (C : Cert) (d : Decoders) (i ctor s hits at_ : F) : Prop :=
  (minorHits C.read.slots i.val (nameOf d ctor) s.val).length = hits.val ∧
    ∀ x, (minorHits C.read.slots i.val (nameOf d ctor) s.val).getLast? = some x → x.1 = at_.val

private theorem scan_pass {i ctor s hits at_ : F} (small : s.val < 2 ^ 28)
    (miss : minorHit C.read.slots i.val (nameOf d ctor) s.val = none)
    (prior : ScanAt C d i ctor s hits at_) : ScanAt C d i ctor (1 + s) hits at_ := by
  unfold ScanAt
  rw [val_succ small, minorHits_succ, miss, Option.toList_none, List.append_nil]
  exact prior

theorem npMinorScan_of_request (S : Setting key params pvs heights traces events d block first C)
    {i ctor s hits at_ : F} (sent : Unit events 352 [block, first, i, ctor, s, hits, at_]) :
    ScanAt C d i ctor s hits at_ := by
  induction n : s.val using Nat.strong_induction_on generalizing s hits at_ with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := _) (.head _) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    · simp only [scanNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨-, -, -, -, rfl, rfl, rfl⟩ := msg
      exact ⟨rfl, fun x h => by simp [minorHits] at h⟩
    · simp only [scanHit, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 110) (by decide))
      obtain ⟨ihs, slot, _⟩ := S.reads.minor (show Unit events 230 [cell r.cur 30, cell r.cur 71,
          cell r.cur 110, 0, cell r.cur 77, cell r.cur 101, cell r.cur 64, cell r.cur 37, cell r.cur 40,
          cell r.cur 107] from live.request (bus := 230) (message := [c 30, c 71, c 110, k 0, c 77,
          c 101, c 64, c 37, c 40, c 107]) (by decide))
      have prior := ih _ (by rw [← n, val_succ small]; omega) (show Unit events 352 [cell r.cur 30,
          cell r.cur 71, cell r.cur 37, cell r.cur 40, cell r.cur 110, cell r.cur 74,
          cell r.cur 27] from live.request (bus := 352) (message := [c 30, c 71, c 37, c 40, c 110,
          c 74, c 27]) (by decide)) rfl
      have hit : minorHit C.read.slots (cell r.cur 37).val (nameOf d (cell r.cur 40)) (cell r.cur 110).val =
          some ((cell r.cur 110).val, ihs) := by
        simp [minorHit, slot]
      unfold ScanAt
      rw [val_succ small, minorHits_succ, hit, val_succ (live.natBound (col := 74) (by decide))]
      exact ⟨by simp [prior.1], fun x h => by
        simp only [Option.toList_some, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at h
        rw [← h]⟩
    · simp only [scanMissCls, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 93) (by decide))
      obtain ⟨ihs, slot, _⟩ := S.reads.minor (show Unit events 230 [cell r.cur 10, cell r.cur 54,
          cell r.cur 93, 0, cell r.cur 60, cell r.cur 84, cell r.cur 47, cell r.cur 20, cell r.cur 96,
          cell r.cur 90] from live.request (bus := 230) (message := [c 10, c 54, c 93, k 0, c 60, c 84,
          c 47, c 20, c 96, c 90]) (by decide))
      have prior := ih _ (by rw [← n, val_succ small]; omega) (show Unit events 352 [cell r.cur 10,
          cell r.cur 54, cell r.cur 17, cell r.cur 23, cell r.cur 93, cell r.cur 57, cell r.cur 7] from
          live.request (bus := 352) (message := [c 10, c 54, c 17, c 23, c 93, c 57, c 7])
          (by decide)) rfl
      have differ := nonzero live (value := c 17 *ₑ k (-1) +ₑ c 20) (bit := 120) (by decide) (by decide)
      simp only [total] at differ
      refine scan_pass small ?_ prior
      have ne : (cell r.cur 20).val ≠ (cell r.cur 17).val := fun same => differ
          (by rw [Fin.ext same]; grind)
      simp [minorHit, slot, ne]
    · simp only [scanMissCtor, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 105) (by decide))
      have request := (show Unit events 230 [cell r.cur 25, cell r.cur 66,
          cell r.cur 105, 0, cell r.cur 72, cell r.cur 96, cell r.cur 59, cell r.cur 32, cell r.cur 108,
          cell r.cur 102] from live.request (bus := 230) (message := [c 25, c 66, c 105, k 0, c 72,
          c 96, c 59, c 32, c 108, c 102]) (by decide))
      obtain ⟨ihs, slot, _⟩ := S.reads.minor request
      have prior := ih _ (by rw [← n, val_succ small]; omega) (show Unit events 352 [cell r.cur 25,
          cell r.cur 66, cell r.cur 32, cell r.cur 35, cell r.cur 105, cell r.cur 69,
          cell r.cur 22] from live.request (bus := 352) (message := [c 25, c 66, c 32, c 35, c 105,
          c 69, c 22]) (by decide)) rfl
      have differ := nonzero live (value := c 35 *ₑ k (-1) +ₑ c 108) (bit := 132) (by decide)
          (by decide)
      simp only [total] at differ
      refine scan_pass small ?_ prior
      have ne := S.name_ne (x := (cell r.cur 108)) (y := (cell r.cur 35))
        (.minor request) fun same => differ
          (by rw [same]; grind)
      simp [minorHit, slot, ne]
    · simp only [scanMotive, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 103) (by decide))
      obtain ⟨_, slot⟩ := S.reads.motive (show Unit events 230 [cell r.cur 20, cell r.cur 64,
          cell r.cur 103, 1, cell r.cur 70, cell r.cur 94, cell r.cur 57, cell r.cur 30, cell r.cur 106,
          cell r.cur 100] from live.request (bus := 230) (message := [c 20, c 64, c 103, k 1, c 70,
          c 94, c 57, c 30, c 106, c 100]) (by decide))
      have prior := ih _ (by rw [← n, val_succ small]; omega) (show Unit events 352 [cell r.cur 20,
          cell r.cur 64, cell r.cur 27, cell r.cur 33, cell r.cur 103, cell r.cur 67,
          cell r.cur 17] from live.request (bus := 352) (message := [c 20, c 64, c 27, c 33, c 103,
          c 67, c 17]) (by decide)) rfl
      exact scan_pass small (by simp [minorHit, slot]) prior

/-- `NpMinorSlot`: the slot is the constructor's only minor premise. -/
theorem npMinorSlot_of_request (S : Setting key params pvs heights traces events d block first C)
    {i ctor s : F} (sent : Unit events 353 [block, first, i, ctor, s]) :
    ∃ ihs, C.read.slots[s.val]? = some (.minor i.val (nameOf d ctor) ihs) ∧
      ConLeche.classMinorSlot (m := Except ConLeche.CheckError) C.read i.val (nameOf d ctor) =
        .ok (s.val, ihs) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := _) (.tail _ (.head _)) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [minorslot, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := msg
  have count := (S.reads.header (show Unit events 222 [cell r.cur 65, cell r.cur 99, cell r.cur 138,
      cell r.cur 135, cell r.cur 120, cell r.cur 108, cell r.cur 105, cell r.cur 123, cell r.cur 111,
      cell r.cur 129, cell r.cur 114, cell r.cur 117, cell r.cur 126, cell r.cur 132, cell r.cur 141,
      cell r.cur 147, cell r.cur 102, cell r.cur 144] from live.request (bus := 222) (message := [c 65,
      c 99, c 138, c 135, c 120, c 108, c 105, c 123, c 111, c 129, c 114, c 117, c 126, c 132, c 141,
      c 147, c 102, c 144]) (by decide))).2.2.1
  obtain ⟨len, last⟩ := npMinorScan_of_request S (show Unit events 352 [cell r.cur 65, cell r.cur 99,
      cell r.cur 72, cell r.cur 75, cell r.cur 129, 1, cell r.cur 154] from live.request (bus := 352)
      (message := [c 65, c 99, c 72, c 75, c 129, k 1, c 154]) (by decide))
  rw [count] at len last
  obtain ⟨x, one⟩ := List.length_eq_one_iff.mp len
  have at_ := last x (by rw [one]; rfl)
  have found : x ∈ minorHits C.read.slots (cell r.cur 72).val (nameOf d (cell r.cur 75)) C.read.slots.length := by
    rw [one]; exact List.mem_singleton.mpr rfl
  obtain ⟨s, _, hit⟩ := List.mem_filterMap.mp found
  unfold minorHit at hit
  split at hit
  · next i' ctor' ihs slot =>
    split at hit
    · next same =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      cases hit
      change s = _ at at_
      subst at_
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨ihs, slot, classMinorSlot_eq one⟩
    · cases hit
  · cases hit

/-! ## Inductive hypotheses of a field -/

/-- `NpIhScan`: from index `l` on, slot `s` has `hits` inductive hypotheses at
field `i`, the first of them at class `t`. -/
def IhScanAt (C : Cert) (s i l hits t : F) : Prop :=
  ∃ n ctor ihs, C.read.slots[s.val]? = some (.minor n ctor ihs) ∧
    ((ihs.drop l.val).filter (·.1 == i.val)).length = hits.val ∧
    ∀ x, ((ihs.drop l.val).filter (·.1 == i.val)).head? = some x → x.2 = t.val

theorem npIhScan_of_request (S : Setting key params pvs heights traces events d block first C)
    {s i l hits t : F} (sent : Unit events 354 [block, first, s, i, l, hits, t]) :
    IhScanAt C s i l hits t := by
  induction n : 2 ^ 28 - l.val using Nat.strong_induction_on generalizing l hits t with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := _) (.tail _ (.tail _ (.head _)))
        (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · simp only [ihscanNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      obtain ⟨ihs, slot, len⟩ := S.reads.minor (show Unit events 230 [cell r.cur 27, cell r.cur 44,
          cell r.cur 83, 0, cell r.cur 50, cell r.cur 74, cell r.cur 37, cell r.cur 34, cell r.cur 86,
          cell r.cur 80] from live.request (bus := 230) (message := [c 27, c 44, c 83, k 0, c 50, c 74,
          c 37, c 34, c 86, c 80]) (by decide))
      exact ⟨_, _, ihs, slot, by simp [← len], by simp [← len]⟩
    · simp only [ihscanHit, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 87) (by decide))
      obtain ⟨_, _, ihs, slot, entry⟩ := S.reads.hypothesis (show Unit events 231 [cell r.cur 65,
          cell r.cur 78, cell r.cur 90, cell r.cur 87, cell r.cur 75, cell r.cur 72] from
          live.request (bus := 231) (message := [c 65, c 78, c 90, c 87, c 75, c 72]) (by decide))
      obtain ⟨_, _, ihs', slot', count, _⟩ := ih _ (by rw [← n, val_succ small]; omega)
          (show Unit events 354 [cell r.cur 65, cell r.cur 78, cell r.cur 90, cell r.cur 84,
          1 + cell r.cur 87, cell r.cur 81, cell r.cur 93] from live.request (bus := 354) (message :=
          [c 65, c 78, c 90, c 84, k 1 +ₑ c 87, c 81, c 93]) (by decide)) rfl
      obtain ⟨-, -, rfl⟩ : _ = _ ∧ _ = _ ∧ ihs' = ihs := by simpa using slot'.symm.trans slot
      rw [(show cell r.cur 75 = cell r.cur 84 from live.column (col := 75) (rhs := c 84)
          (by decide))] at entry
      have cons := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp entry).1
      rw [(List.getElem?_eq_some_iff.mp entry).2] at cons
      rw [val_succ small] at count
      refine ⟨_, _, ihs', slot, ?_, ?_⟩
      · rw [cons, val_succ (live.natBound (col := 81) (by decide)), ← count]
        simp
      · rw [cons]
        simp
    · simp only [ihscanMiss, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 49) (by decide))
      obtain ⟨_, _, ihs, slot, entry⟩ := S.reads.hypothesis (show Unit events 231 [cell r.cur 27,
          cell r.cur 40, cell r.cur 52, cell r.cur 49, cell r.cur 37, cell r.cur 34] from
          live.request (bus := 231) (message := [c 27, c 40, c 52, c 49, c 37, c 34]) (by decide))
      obtain ⟨_, _, ihs', slot', count, head⟩ := ih _ (by rw [← n, val_succ small]; omega)
          (show Unit events 354 [cell r.cur 27, cell r.cur 40, cell r.cur 52, cell r.cur 46,
          1 + cell r.cur 49, cell r.cur 43, cell r.cur 55] from live.request (bus := 354) (message :=
          [c 27, c 40, c 52, c 46, k 1 +ₑ c 49, c 43, c 55]) (by decide)) rfl
      obtain ⟨-, -, rfl⟩ : _ = _ ∧ _ = _ ∧ ihs' = ihs := by simpa using slot'.symm.trans slot
      have differ := nonzero live (value := c 37 +ₑ c 46 *ₑ k (-1)) (bit := 58) (by decide) (by decide)
      simp only [total] at differ
      have ne : (cell r.cur 37).val ≠ (cell r.cur 46).val := fun same => differ
          (by rw [Fin.ext same]; grind)
      have cons := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp entry).1
      rw [(List.getElem?_eq_some_iff.mp entry).2] at cons
      rw [val_succ small] at count head
      have same : (ihs'.drop (cell r.cur 49).val).filter (·.1 == (cell r.cur 46).val) =
          (ihs'.drop ((cell r.cur 49).val + 1)).filter (·.1 == (cell r.cur 46).val) := by
        rw [cons]
        simp [ne]
      exact ⟨_, _, ihs', slot, by rw [same]; exact count, by rw [same]; exact head⟩

/-! ## A constructor by name -/

/-- `NpPreFind`: from position `j` on, the first constructor of the class with
this name is the one at position `x`. -/
def FindAt (C : Cert) (d : Decoders) (i ctor j x : F) : Prop :=
  ∃ xs y, C.ctors[i.val]? = some xs ∧ xs[x.val]? = some y ∧
    (xs.drop j.val).find? (·.cv.name == nameOf d ctor) = some y

theorem ctor_split {i j : Nat} {x : ConLeche.ClassCtor} (h : C.ctor i j = some x) :
    ∃ xs, C.ctors[i]? = some xs ∧ xs[j]? = some x := by
  simpa [Cert.ctor, Option.bind_eq_some_iff] using h

theorem npPreFind_of_request (S : Setting key params pvs heights traces events d block first C)
    {i ctor j x : F} (sent : Unit events 364 [block, first, i, ctor, j, x]) : FindAt C d i ctor j x := by
  induction n : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j x with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [prefindHit, prefindMiss])
        (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [prefindHit, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      obtain ⟨_, y, _, entry, _, name, _⟩ := S.reads.genCtor (show Unit events 234 [cell r.cur 27,
          cell r.cur 61, cell r.cur 34, cell r.cur 64, cell r.cur 37, cell r.cur 67, cell r.cur 73,
          cell r.cur 82, cell r.cur 70] from live.request (bus := 234) (message := [c 27, c 61, c 34,
          c 64, c 37, c 67, c 73, c 82, c 70]) (by decide))
      obtain ⟨xs, row, at_⟩ := ctor_split entry
      refine ⟨xs, y, row, at_, ?_⟩
      have cons := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp at_).1
      rw [(List.getElem?_eq_some_iff.mp at_).2] at cons
      rw [cons]
      simp [name]
    · simp only [prefindMiss, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 64) (by decide))
      have request := (show Unit events 234 [cell r.cur 27,
          cell r.cur 61, cell r.cur 34, cell r.cur 64, cell r.cur 73, cell r.cur 67, cell r.cur 97,
          cell r.cur 106, cell r.cur 70] from live.request (bus := 234) (message := [c 27, c 61, c 34,
          c 64, c 73, c 67, c 97, c 106, c 70]) (by decide))
      obtain ⟨_, z, _, entry, _, name, _⟩ := S.reads.genCtor request
      obtain ⟨xs, row, at_⟩ := ctor_split entry
      obtain ⟨xs', y, row', found, rest⟩ := ih _ (by rw [← n, val_succ small]; omega)
          (show Unit events 364 [cell r.cur 27, cell r.cur 61, cell r.cur 34, cell r.cur 37,
          1 + cell r.cur 64, cell r.cur 115] from live.request (bus := 364) (message := [c 27, c 61,
          c 34, c 37, k 1 +ₑ c 64, c 115]) (by decide)) rfl
      obtain rfl : xs = xs' := by simpa using row.symm.trans row'
      have differ := nonzero live (value := c 37 *ₑ k (-1) +ₑ c 73) (bit := 118) (by decide) (by decide)
      simp only [total] at differ
      have ne := S.name_ne (x := (cell r.cur 73)) (y := (cell r.cur 37))
        (.generated request) fun same => differ
          (by rw [same]; grind)
      have cons := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp at_).1
      rw [(List.getElem?_eq_some_iff.mp at_).2] at cons
      refine ⟨xs, y, row, found, ?_⟩
      rw [val_succ small] at rest
      rw [cons, List.find?_cons_of_neg (by simp [name, ne])]
      exact rest

/-! ## The recursor of a class -/

/-- `NpRecOfScan`: no recursor below `r` eliminates class `t`. -/
def RecScanAt (C : Cert) (t r : F) : Prop :=
  ∀ i < r.val, i < C.recs.length ∧ C.read.recCls.getD i 0 ≠ t.val

theorem npRecOfScan_of_request (S : Setting key params pvs heights traces events d block first C)
    {t r : F} (sent : Unit events 366 [block, first, t, r]) : RecScanAt C t r := by
  induction n : r.val using Nat.strong_induction_on generalizing r with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [recofscanNil, recofscanMiss])
        (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [recofscanNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨-, -, -, rfl⟩ := msg
      exact fun i h => absurd h (Nat.not_lt_zero i)
    · simp only [recofscanMiss, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 55) (by decide))
      obtain ⟨cv, entry, _, target⟩ := S.reads.recursor (show Unit events 228 [cell r.cur 27,
          cell r.cur 37, cell r.cur 55, cell r.cur 67, cell r.cur 49, cell r.cur 94, cell r.cur 52,
          cell r.cur 58, cell r.cur 34, cell r.cur 40] from live.request (bus := 228) (message := [c 27,
          c 37, c 55, c 67, c 49, c 94, c 52, c 58, c 34, c 40]) (by decide))
      have prior := ih _ (by rw [← n, val_succ small]; omega) (show Unit events 366 [cell r.cur 27,
          cell r.cur 37, cell r.cur 91, cell r.cur 55] from live.request (bus := 366) (message := [c 27,
          c 37, c 91, c 55]) (by decide)) rfl
      have differ := nonzero live (value := c 34 +ₑ c 91 *ₑ k (-1)) (bit := 97) (by decide) (by decide)
      simp only [total] at differ
      have ne : (cell r.cur 34).val ≠ (cell r.cur 91).val := fun same => differ
          (by rw [Fin.ext same]; grind)
      intro i below
      rw [val_succ small] at below
      rcases Nat.lt_succ_iff_lt_or_eq.mp below with less | rfl
      · exact prior i less
      · exact ⟨(List.getElem?_eq_some_iff.mp entry).1, by simp [List.getD_eq_getElem?_getD, target, ne]⟩

/-- `NpRecOf`: the first recursor whose class is `t`. -/
theorem npRecOf_of_request (S : Setting key params pvs heights traces events d block first C)
    {t slot : F} (sent : Unit events 367 [block, first, t, slot]) :
    ConLeche.classRecOf C.read.recCls C.recs t.val = some (nameOf d slot) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [recof]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [recof, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
  have before := npRecOfScan_of_request S (show Unit events 366 [cell r.cur 65, cell r.cur 72,
      cell r.cur 126, cell r.cur 90] from live.request (bus := 366) (message := [c 65, c 72, c 126,
      c 90]) (by decide))
  obtain ⟨cv, entry, name, target⟩ := S.reads.recursor (show Unit events 228 [cell r.cur 65,
      cell r.cur 72, cell r.cur 90, cell r.cur 102, cell r.cur 84, cell r.cur 129, cell r.cur 87,
      cell r.cur 93, cell r.cur 126, cell r.cur 75] from live.request (bus := 228) (message := [c 65,
      c 72, c 90, c 102, c 84, c 129, c 87, c 93, c 126, c 75]) (by decide))
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  have found : (List.range C.recs.length).find? (fun i => C.read.recCls.getD i 0 == (cell r.cur 126).val) =
      some (cell r.cur 90).val := by
    rw [List.find?_range_eq_some]
    exact ⟨by simp [List.getD_eq_getElem?_getD, target], List.mem_range.mpr inside, fun i below => by
      simpa using (before i below).2⟩
  rw [ConLeche.classRecOf, found, Option.map_some, List.getD_eq_getElem?_getD, entry, Option.getD_some,
      name]

end VLean.K.Nested.Generator
