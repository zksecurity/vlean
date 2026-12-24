import Proof.K.Nested.Classes.Positions

/-! The induction hypotheses of one minor premise (`NpCRIh`, bus 336): con-leche's
`filterMap` over the minor's opened binders, one row per outcome of its matches. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
open CoreSoundness (Names)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat}

/-- The match of `classReadMinor` at the type `ty` of one opened binder: the field index
and class of an induction hypothesis. -/
def ihOf (nP : Nat) (motPos : List Nat) (d : Nat) (ty : ConLeche.Expr) : Option (Nat × Nat) :=
  match ty.piResult.getAppFn with
  | .fvar p' _ =>
    match ConLeche.classOfMotiveVar nP motPos p' with
    | some t =>
      match ty.piResult.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .fvar f _ => if d ≤ f then some (f - d, t) else none
        | _ => none
      | none => none
    | none => none
  | _ => none

/-- The induction hypotheses among the binders `fvs` from index `q` on. -/
def ihsFrom (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List ConLeche.Expr) (q : Nat) :
    List (Nat × Nat) :=
  ((List.range fvs.length).drop q).filterMap fun i =>
    ihOf nP motPos d (fvs.getD i default).fvarTypeD

theorem ihsFrom_step {nP : Nat} {motPos : List Nat} {d : Nat} {fvs : List ConLeche.Expr} {q : Nat}
    {i : Nat} {ty : ConLeche.Expr} (found : fvs[q]? = some (.fvar i ty)) :
    ihsFrom nP motPos d fvs q =
      (ihOf nP motPos d ty).toList ++ ihsFrom nP motPos d fvs (q + 1) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  unfold ihsFrom
  rw [List.drop_eq_getElem_cons (by simpa using inside), List.getElem_range, List.filterMap_cons]
  simp only [List.getD_eq_getElem?_getD, found, Option.getD_some, ConLeche.Expr.fvarTypeD]
  cases ihOf nP motPos d ty <;> rfl

/-- What a unit NpCRIh request says about the hypotheses `ihs` of the witness's minor. -/
def IhsMeaning (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List ConLeche.Expr)
    (slots : List ConLeche.ClassSlot) (q s l : Nat) : Prop :=
  ∀ cls C ihs, slots[s]? = some (.minor cls C ihs) → ihsFrom nP motPos d fvs q = ihs.drop l

theorem IhsMeaning.skip {nP : Nat} {motPos : List Nat} {d : Nat} {fvs : List ConLeche.Expr}
    {slots : List ConLeche.ClassSlot} {q s l i : Nat} {ty : ConLeche.Expr}
    (found : fvs[q]? = some (.fvar i ty)) (none : ihOf nP motPos d ty = none)
    (rest : IhsMeaning nP motPos d fvs slots (q + 1) s l) :
    IhsMeaning nP motPos d fvs slots q s l := by
  intro cls C ihs slot
  rw [ihsFrom_step found, none]
  exact rest _ _ _ slot

/-- A range-checked difference of two naturals is their difference. -/
theorem sub_row {left right diff : F} (small : left.val < 2 ^ 28) (bound : diff.val < 2 ^ 28)
    (eq : diff = right - left) : left.val ≤ right.val ∧ diff.val = right.val - left.val := by
  have le := le28 small bound eq
  exact ⟨le, by rw [eq]; exact Fin.sub_val_of_le le⟩

/-- The class of a variable, from a unit NpFindN request at its distance from the parameters. -/
theorem classOf_found {nP v idx pos : Nat} {motPos : List Nat} (above : nP ≤ pos)
    (value : v = pos - nP) (find : FindMeaning motPos v 0 idx) :
    ConLeche.classOfMotiveVar nP motPos pos = if idx = motPos.length then none else some idx := by
  rw [ConLeche.classOfMotiveVar, ite_eq_left above, ← value]
  simpa using find.2.2

/-- The facts which every row after the last binder reads: the binder at `q`, its type,
and the spine of the type's result. -/
private theorem binder_row (store : Store key params pvs heights traces events d)
    (helpers : HelperChecks key) (names : Names) {m : LevelNorm.Member} {r : Frame}
    (live : Active params events m r) {fv fvs q ty n pds res h args : Nat}
    (rec1 : Apps.exprRecord m.selector fv ∈ m.reads)
    (tag : eq m.selector (fv+1) (k 1) ∈ m.zeros) (annot : eq m.selector (fv+3) (c ty) ∈ m.zeros)
    (get : need m.selector 8 [c fvs, c q, c fv] ∈ m.reads)
    (pis : need m.selector 201 [c ty, c n, c pds, c res] ∈ m.reads)
    (spine : need m.selector 15 [c res, c h, c args] ∈ m.reads) :
    (∃ i, (readTerms names d traces (cell r.cur fvs))[(cell r.cur q).val]? =
      some (.fvar i (readTerm names d traces (cell r.cur ty)))) ∧
    (readTerm names d traces (cell r.cur ty)).piResult.getAppFn =
      readTerm names d traces (cell r.cur h) ∧
    (readTerm names d traces (cell r.cur ty)).piResult.getAppArgs =
      readTerms names d traces (cell r.cur args) := by
  have found := Occur.getTermAt store helpers.infer.get names (live.request get)
  simp only [total] at found
  rw [(fvar_row store names live rec1 tag).1, live.column annot] at found
  have binders := (Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat names
    (live.request pis)).1
  have head := spine_row store helpers.spine names (live.request spine)
  simp only [total] at found binders head
  rw [piResult_eq, binders]
  exact ⟨⟨_, found⟩, head⟩

set_option maxHeartbeats 1000000 in
/-- A unit NpCRIh request reads the remaining induction hypotheses of its minor slot. -/
theorem npCRIh_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (reads : HeaderReads events d traces b first p w rows slotClass) {mp dep fvs q s l : F}
    (sent : ((336, [b, first, mp, dep, fvs, q, s, l]), (1 : F)) ∈ events) :
    IhsMeaning p.original.numParams (positions d traces mp) dep.val
      (readTerms (blockNames p.original.large) d traces fvs) w.read.slots q.val s.val l.val := by
  let names := blockNames p.original.large
  induction rank : (readTerms names d traces fvs).length - q.val using Nat.strong_induction_on
      generalizing q l with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 336) (rows := [crihNil, crihHit, crihSkipHead, crihSkipMotiveMiss,
        crihSkipMotiveLow, crihSkipNoargs, crihSkipLasthead, crihSkipBelow]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have len := (Occur.array_length store live (start := 112) (by decide)).1
      rw [show cell r.cur (112 + 4) = cell r.cur 162 from
        live.column (col := 116) (rhs := c 162) (by decide)] at len
      have entry := reads.slots (live.request (bus := 230) (message := [c 65, c 109, c 165,
        c 152, c 119, c 146, c 102, c 72, c 75, c 143]) (by decide))
      simp only [total] at entry
      intro cls C ihs slot
      rcases entry with ⟨_, _, other⟩ | ⟨_, ihs', count, same⟩
      · simp [slot] at other
      · simp only [slot, Option.some.injEq, ConLeche.ClassSlot.minor.injEq] at same
        rw [← same.2.2] at count
        rw [List.drop_eq_nil_of_le count.le]
        unfold ihsFrom
        rw [List.drop_eq_nil_of_le (by simp [len])]
        rfl
    · obtain ⟨⟨_, found⟩, head, args⟩ := binder_row store helpers names live (fv := 92) (fvs := 101)
        (q := 198) (ty := 216) (n := 195) (pds := 188) (res := 201) (h := 108) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have counts : p.original.numParams = (cell r.cur 144).val := (reads.counts
        (live.request (bus := 222) (message := header 79 89 126) (by decide))).1
      obtain ⟨headVar, _⟩ := fvar_row store names live (start := 108) (by decide) (by decide)
      obtain ⟨above, value⟩ := sub_row (left := cell r.cur 144) (right := cell r.cur 110)
        (live.natBound (col := 144) (by decide))
        (live.bound (s := ⟨c 3, c 110 +ₑ (c 144 *ₑ k (-1)), 225, 226⟩) (by decide) live.live)
        (by simp only [total]; grind)
      have find := npFindN_of_request store checked helpers.infer.get (live.request (bus := 337)
        (message := [c 181, c 110 +ₑ (c 144 *ₑ k (-1)), k 0, c 213]) (by decide))
      have len : (positions d traces (cell r.cur 181)).length = (cell r.cur 185).val := by
        simpa [positions] using (Occur.array_length store live (start := 181) (by decide)).1
      have below := Instantiation.lt_of_split (live.natBound (col := 213) (by decide))
        (live.bound (s := ⟨c 3, (k (-1) +ₑ c 185) +ₑ (c 213 *ₑ k (-1)), 227, 228⟩)
          (by decide) live.live) (right := cell r.cur 185) (by simp only [total]; grind)
      have cls := classOf_found (counts ▸ above) (counts ▸ value) find
      rw [ite_eq_right (by simp only [len, total]; omega)] at cls
      obtain ⟨_, last⟩ := last_row store names live (start := 65) (by decide) (by decide)
      obtain ⟨headLast, _⟩ := spine_row store helpers.spine names
        (live.request (bus := 15) (message := [c 68, c 117, c 72]) (by decide))
      obtain ⟨lastVar, _⟩ := fvar_row store names live (start := 117) (by decide) (by decide)
      obtain ⟨le, field⟩ := sub_row (left := cell r.cur 86) (right := cell r.cur 119)
        (live.natBound (col := 86) (by decide))
        (live.bound (s := ⟨c 3, (c 86 *ₑ k (-1)) +ₑ c 119, 229, 230⟩) (by decide) live.live)
        (by simp only [total]; grind)
      obtain ⟨cls', C', ihs', slot', entry⟩ := reads.ihs (live.request (bus := 231)
        (message := [c 79, c 89, c 210, c 178, (c 86 *ₑ k (-1)) +ₑ c 119, c 213]) (by decide))
      have next := valAddOne (live.natBound (col := 198) (by decide))
      have more := valAddOne (live.natBound (col := 178) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 79, c 89, c 181, c 86, c 101, k 1 +ₑ c 198, c 210, k 1 +ₑ c 178])
        (by decide)) rfl
      simp only [total] at rest slot' entry field headLast cls
      rw [next, more] at rest
      intro cls0 C ihs slot
      obtain ⟨rfl, rfl, rfl⟩ : cls0 = cls' ∧ C = C' ∧ ihs = ihs' := by
        simpa [slot] using slot'
      obtain ⟨inside, atL⟩ := List.getElem?_eq_some_iff.mp entry
      rw [ihsFrom_step found, rest _ _ _ slot, List.drop_eq_getElem_cons inside, atL]
      have out : ihOf p.original.numParams (positions d traces (cell r.cur 181)) (cell r.cur 86).val
          (readTerm names d traces (cell r.cur 216)) =
            some ((cell r.cur 119).val - (cell r.cur 86).val, (cell r.cur 213).val) := by
        simp only [ihOf, head, headVar, cls, args, last, headLast, lastVar, le, ite_true]
      rw [out, field]
      rfl
    · obtain ⟨⟨_, found⟩, head, _⟩ := binder_row store helpers names live (fv := 47) (fvs := 56)
        (q := 92) (ty := 107) (n := 89) (pds := 82) (res := 95) (h := 63) (args := 27)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have tag := nonzero_row live (value := k (-1) +ₑ c 64) (flag := 116) (inverse := 117)
        (by decide) (by decide)
      have other := not_fvar_row store names live (start := 63) (by decide) (by
        intro one
        exact tag (by simp only [total, one]; decide))
      have next := valAddOne (live.natBound (col := 92) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 34, c 44, c 75, c 41, c 56, k 1 +ₑ c 92, c 104, c 72]) (by decide)) rfl
      simp only [total, next] at rest
      refine rest.skip found ?_
      simp only [ihOf, head]
    · obtain ⟨⟨_, found⟩, head, _⟩ := binder_row store helpers names live (fv := 85) (fvs := 94)
        (q := 182) (ty := 197) (n := 179) (pds := 172) (res := 185) (h := 101) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have counts : p.original.numParams = (cell r.cur 128).val := (reads.counts
        (live.request (bus := 222) (message := header 72 82 110) (by decide))).1
      obtain ⟨headVar, _⟩ := fvar_row store names live (start := 101) (by decide) (by decide)
      obtain ⟨above, value⟩ := sub_row (left := cell r.cur 128) (right := cell r.cur 103)
        (live.natBound (col := 128) (by decide))
        (live.bound (s := ⟨c 4, c 103 +ₑ (c 128 *ₑ k (-1)), 206, 207⟩) (by decide) live.live)
        (by simp only [total]; grind)
      have find := npFindN_of_request store checked helpers.infer.get (live.request (bus := 337)
        (message := [c 165, c 103 +ₑ (c 128 *ₑ k (-1)), k 0, c 169]) (by decide))
      have len : (positions d traces (cell r.cur 165)).length = (cell r.cur 169).val := by
        simpa [positions] using (Occur.array_length store live (start := 165) (by decide)).1
      have cls := classOf_found (counts ▸ above) (counts ▸ value) find
      rw [ite_eq_left (by simp only [len, total])] at cls
      have next := valAddOne (live.natBound (col := 182) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 72, c 82, c 165, c 79, c 94, k 1 +ₑ c 182, c 194, c 162]) (by decide)) rfl
      simp only [total, next] at rest cls
      exact rest.skip found (by simp only [ihOf, head, headVar, cls])
    · obtain ⟨⟨_, found⟩, head, _⟩ := binder_row store helpers names live (fv := 85) (fvs := 94)
        (q := 182) (ty := 197) (n := 179) (pds := 172) (res := 185) (h := 101) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have counts : p.original.numParams = (cell r.cur 128).val := (reads.counts
        (live.request (bus := 222) (message := header 72 82 110) (by decide))).1
      obtain ⟨headVar, small⟩ := fvar_row store names live (start := 101) (by decide) (by decide)
      have low := Instantiation.lt_of_split small
        (live.bound (s := ⟨c 5, (k (-1) +ₑ (c 103 *ₑ k (-1))) +ₑ c 128, 206, 207⟩)
          (by decide) live.live) (right := cell r.cur 128) (by simp only [total]; grind)
      have cls : ConLeche.classOfMotiveVar p.original.numParams (positions d traces (cell r.cur 165))
          (cell r.cur 103).val = none := by
        have low : (cell r.cur 103).val < (cell r.cur 128).val := low
        rw [ConLeche.classOfMotiveVar, ite_eq_right (by omega)]
      have next := valAddOne (live.natBound (col := 182) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 72, c 82, c 165, c 79, c 94, k 1 +ₑ c 182, c 194, c 162]) (by decide)) rfl
      simp only [total, next] at rest
      exact rest.skip found (by simp only [ihOf, head, headVar, cls])
    · obtain ⟨⟨_, found⟩, head, args⟩ := binder_row store helpers names live (fv := 85) (fvs := 94)
        (q := 182) (ty := 200) (n := 179) (pds := 172) (res := 185) (h := 101) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have none := nil_row store live (start := 65) (by decide) (by decide)
      have next := valAddOne (live.natBound (col := 182) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 72, c 82, c 165, c 79, c 94, k 1 +ₑ c 182, c 194, c 162]) (by decide)) rfl
      simp only [total, next] at rest
      refine rest.skip found ?_
      simp only [ihOf, args, readTerms, none, List.map_nil, List.getLast?_nil]
      split <;> try rfl
      split <;> rfl
    · obtain ⟨⟨_, found⟩, head, args⟩ := binder_row store helpers names live (fv := 92) (fvs := 101)
        (q := 198) (ty := 216) (n := 195) (pds := 188) (res := 201) (h := 108) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_, last⟩ := last_row store names live (start := 65) (by decide) (by decide)
      obtain ⟨headLast, _⟩ := spine_row store helpers.spine names
        (live.request (bus := 15) (message := [c 68, c 117, c 72]) (by decide))
      simp only [total] at headLast
      have tag := nonzero_row live (value := k (-1) +ₑ c 118) (flag := 229) (inverse := 230)
        (by decide) (by decide)
      have other := not_fvar_row store names live (start := 117) (by decide) (by
        intro one
        exact tag (by simp only [total, one]; decide))
      have next := valAddOne (live.natBound (col := 198) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 79, c 89, c 181, c 86, c 101, k 1 +ₑ c 198, c 210, c 178]) (by decide)) rfl
      simp only [total, next] at rest
      refine rest.skip found ?_
      simp only [ihOf, args, last, headLast]
      split <;> try rfl
      split <;> rfl
    · obtain ⟨⟨_, found⟩, head, args⟩ := binder_row store helpers names live (fv := 92) (fvs := 101)
        (q := 198) (ty := 216) (n := 195) (pds := 188) (res := 201) (h := 108) (args := 65)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_, last⟩ := last_row store names live (start := 65) (by decide) (by decide)
      obtain ⟨headLast, _⟩ := spine_row store helpers.spine names
        (live.request (bus := 15) (message := [c 68, c 117, c 72]) (by decide))
      simp only [total] at headLast
      obtain ⟨lastVar, small⟩ := fvar_row store names live (start := 117) (by decide) (by decide)
      have low := Instantiation.lt_of_split small
        (live.bound (s := ⟨c 8, (k (-1) +ₑ c 86) +ₑ (c 119 *ₑ k (-1)), 229, 230⟩)
          (by decide) live.live) (right := cell r.cur 86) (by simp only [total]; grind)
      have next := valAddOne (live.natBound (col := 198) (by decide))
      have rest := ih _ (rank ▸ (by
          have := (List.getElem?_eq_some_iff.mp found).1
          simp only [total, next]; omega)) (live.request (bus := 336)
        (message := [c 79, c 89, c 181, c 86, c 101, k 1 +ₑ c 198, c 210, c 178]) (by decide)) rfl
      simp only [total, next] at rest
      refine rest.skip found ?_
      simp only [ihOf, args, last, headLast, lastVar, Nat.not_le_of_lt low, ite_false]
      split <;> try rfl
      split <;> rfl

end VLean.K.Nested.Classes
