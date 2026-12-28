import Proof.K.Nested.Iota.Rows

/-! `NpIotaFrame` and `NpMinors`: con-leche's frame of a recursor type and
the prefix positions of the minor premises of one motive. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def FrameMeaning (names : Names) (d : Decoders) (traces : List (Option Trace)) (sh : ConLeche.BlockShape)
    (r prefix_ doms body u : F) : Prop :=
  ∃ rc, sh.recs[r.val]? = some rc ∧ ConLeche.iotaFrame rc.cvR rc.mI rc.rP =
    some (readTerms names d traces prefix_, readTerms names d traces doms,
      readTerm names d traces body, level names (Levels.read traces u))

/-- The test of `minorsOf` at one prefix position. -/
def minorAt (pre : List ConLeche.Expr) (mot q : Nat) : Bool :=
  match ((pre.getD q default).piTele.2).getAppFn with
  | .bvar m => decide (mot < q) && m == (pre.getD q default).piTele.1 + (q - 1 - mot)
  | _ => false

theorem minorsOf_eq (pre : List ConLeche.Expr) (mot : Nat) :
    ConLeche.minorsOf pre mot = (List.range pre.length).filter (minorAt pre mot) := rfl

/-- The accumulator after the first `q` prefix positions holds the variables
of the minor premises among them. -/
def MinorsMeaning (names : Names) (d : Decoders) (traces : List (Option Trace)) (sh : ConLeche.BlockShape)
    (r mot q acc : F) : Prop :=
  ∀ rc pre doms body u, sh.recs[r.val]? = some rc →
    ConLeche.iotaFrame rc.cvR rc.mI rc.rP = some (pre, doms, body, u) →
    q.val ≤ pre.length ∧ readTerms names d traces acc =
      ((List.range q.val).filter (minorAt pre mot.val)).map ConLeche.Expr.bvar

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {sh : ConLeche.BlockShape} {pre large : Nat}
  {find : ConLeche.Name → Option ConLeche.ConstantInfo} {annotations : Nat → Option Nat}

theorem npIotaFrame_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names)
    {b first i prefix_ doms body u : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 386 [b, first, i, prefix_, doms, body, u]) :
    FrameMeaning names d traces sh i prefix_ doms body u := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus checked (rows := frameMembers) (by simp [buses]))
      (by decide : 386 ≠ 2) sent
  simp only [frameMembers, List.mem_singleton] at among
  subst among
  change [cell r.cur 61, cell r.cur 115, cell r.cur 195, cell r.cur 188, cell r.cur 99, cell r.cur 68,
    cell r.cur 243] = _ at message
  simp only [List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  obtain ⟨rc, found, prefixLen, major, _, _, type⟩ := block.recursor (live.request (bus := 228)
    (message := [c 61, c 115, c 195, c 207, c 182, c 231, c 185, c 234, c 77, c 118]) (by decide))
  obtain ⟨_, _, recPrefix⟩ := block.header (live.request (bus := 222)
    (message := [c 61, c 115, c 163, c 160, c 145, c 133, c 130, c 148, c 136, c 154, c 139, c 142,
      c 151, c 157, c 166, c 172, c 127, c 169]) (by decide))
  have outer := look.strip (live.request (bus := 199) (message := [c 234, c 166, c 188, c 198]) (by decide))
  have inner := look.strip (live.request (bus := 199)
    (message := [c 198, (k 1 +ₑ c 182), c 99, c 68]) (by decide))
  have head := (look.spine (live.request (bus := 15) (message := [c 68, c 52, c 45]) (by decide))).1
  have var := bvar_at set names live (start := 52) (x := 179) (by decide) (by decide) (by decide)
  have motive := look.get (live.request (bus := 8)
    (message := [c 188, (((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192), c 80]) (by decide))
  have result := (look.piAll (live.request (bus := 201) (message := [c 80, c 96, c 89, c 106]) (by decide))).1
  have sort := Compare.sort_at set live (start := 106) (x := 243) (by decide) (by decide)
  obtain ⟨len, lenBound⟩ : (readTerms names d traces (cell r.cur 188)).length = (cell r.cur 192).val ∧
      (cell r.cur 192).val < 2 ^ 28 := terms_length set names live (start := 188) (by decide)
  have kBound := live.natBound (col := 179) (by decide)
  have nBound := live.natBound (col := 182) (by decide)
  have low := lt_at live (x := cell r.cur 182) (y := cell r.cur 179) (lo := 250) (hi := 251)
    (e := (k (-1) +ₑ c 179) +ₑ (c 182 *ₑ k (-1))) nBound (by decide) (by simp only [total]; grind)
  have sum := val_add nBound lenBound
  have high := le_at live (x := cell r.cur 179) (y := cell r.cur 182 + cell r.cur 192) (lo := 252) (hi := 253)
    (e := ((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192) kBound (by decide) (by simp only [total]; grind)
  have position : (cell r.cur 179 * -1 + cell r.cur 182 + cell r.cur 192).val =
      (cell r.cur 192).val - 1 - ((cell r.cur 179).val - ((cell r.cur 182).val + 1)) := by
    have bound := live.bound (s := ⟨c 5, ((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192, 252, 253⟩)
      (by decide) live.live
    simp only [total] at bound
    rw [sub_val bound kBound (show _ = cell r.cur 182 + cell r.cur 192 by grind), sum]
    omega
  simp only [total] at type recPrefix major outer inner head motive result
  rw [recPrefix, ← prefixLen, ← type] at outer
  rw [valAddOne nBound] at inner
  have width : rc.mI - rc.rP = (cell r.cur 182).val := by omega
  refine ⟨rc, found, ?_⟩
  simp only [ConLeche.iotaFrame, outer, width, inner, Option.bind_eq_bind, Option.bind_some,
    ConLeche.motiveLevel?, head, var, len]
  rw [ite_eq_left (show _ ∧ _ from ⟨by omega, by omega⟩), ← position,
    List.getD_eq_getElem?_getD, motive, Option.getD_some, piResult_eq, result]
  simp only [readTerm, sort, term, Option.bind_some, Option.pure_def]

/-- One step of the search, from the readings shared by its four rules. -/
private theorem minors_step (look : Lookups events d traces names) {prefix_ doms body u : F}
    {i mot q acc acc2 x n ds res hd args : F} (qBound : q.val < 2 ^ 28)
    (frame : FrameMeaning names d traces sh i prefix_ doms body u)
    (rest : MinorsMeaning names d traces sh i mot q acc)
    (entry : UnitRequest events 8 [prefix_, q, x]) (tele : UnitRequest events 201 [x, n, ds, res])
    (spine : UnitRequest events 15 [res, hd, args])
    (extend : ∀ hit : Bool, hit = (match readTerm names d traces hd with
        | .bvar m => decide (mot.val < q.val) && m == n.val + (q.val - 1 - mot.val)
        | _ => false) →
      readTerms names d traces acc2 =
        readTerms names d traces acc ++ (if hit then [.bvar q.val] else [])) :
    MinorsMeaning names d traces sh i mot (1 + q) acc2 := by
  intro rc pre' doms' body' u' found framed
  obtain ⟨bound, before⟩ := rest rc pre' doms' body' u' found framed
  obtain ⟨rc', found', framed'⟩ := frame
  cases found.symm.trans found'
  have same := Option.some.inj (framed.symm.trans framed')
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  have at_ := look.get entry
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨binders, count⟩ := look.piAll tele
  have head := (look.spine spine).1
  rw [valAddOne qBound]
  refine ⟨inside, ?_⟩
  rw [extend _ rfl, before, List.range_succ, List.filter_append, List.map_append]
  congr 1
  have test : minorAt (readTerms names d traces prefix_) mot.val q.val =
      (match readTerm names d traces hd with
        | .bvar m => decide (mot.val < q.val) && m == n.val + (q.val - 1 - mot.val)
        | _ => false) := by
    simp only [minorAt, List.getD_eq_getElem?_getD, at_, Option.getD_some, piTele_eq, binders, head, count]
  simp only [List.filter_cons, test, List.filter_nil]
  generalize (match readTerm names d traces hd with
    | .bvar m => decide (mot.val < q.val) && m == n.val + (q.val - 1 - mot.val)
    | _ => false) = hit
  cases hit <;> rfl

theorem npMinors_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names)
    {b first i mot q acc : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 387 [b, first, i, mot, q, acc]) :
    MinorsMeaning names d traces sh i mot q acc := by
  induction rank : q.val using Nat.strong_induction_on generalizing q acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus checked (rows := minorsMembers) (by simp [buses]))
        (by decide : 387 ≠ 2) sent
    simp only [minorsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    · change [cell r.cur 52, cell r.cur 59, cell r.cur 65, cell r.cur 62, 0, cell r.cur 45] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      intro rc pre' doms' body' u' _ _
      exact ⟨Nat.zero_le _, by
        rw [terms_nil set names live (start := 45) (by decide) (by decide)]; rfl⟩
    · change [cell r.cur 59, cell r.cur 98, cell r.cur 145, cell r.cur 120, 1 + cell r.cur 133,
        cell r.cur 52] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have qBound := live.natBound (col := 133) (by decide)
      have motBound := live.natBound (col := 120) (by decide)
      have nBound := live.natBound (col := 123) (by decide)
      have mBound := live.natBound (col := 117) (by decide)
      have after := lt_at live (x := cell r.cur 120) (y := cell r.cur 133) (lo := 164) (hi := 165)
        (e := (k (-1) +ₑ (c 120 *ₑ k (-1))) +ₑ c 133) motBound (by decide) (by simp only [total]; grind)
      refine minors_step look qBound
        (npIotaFrame_of_request set checked look block (live.request (bus := 386)
          (message := [c 59, c 98, c 145, c 126, c 84, c 66, c 157]) (by decide)))
        (ih _ (by rw [← rank, valAddOne qBound]; exact Nat.lt_succ_self _)
          (live.request (bus := 387) (message := [c 59, c 98, c 145, c 120, c 133, c 45]) (by decide)) rfl)
        (live.request (bus := 8) (message := [c 126, c 133, c 75]) (by decide))
        (live.request (bus := 201) (message := [c 75, c 123, c 91, c 148]) (by decide))
        (live.request (bus := 15) (message := [c 148, c 108, c 101]) (by decide)) ?_
      intro hit value
      have var := bvar_at set names live (start := 108) (x := 117) (by decide) (by decide) (by decide)
      have index := live.column (col := 117)
        (rhs := ((k (-1) +ₑ (c 120 *ₑ k (-1))) +ₑ c 123) +ₑ c 133) (by decide)
      have sum := congrArg Fin.val (show (1 + cell r.cur 120) + cell r.cur 117 =
        cell r.cur 123 + cell r.cur 133 by rw [index]; simp only [total]; grind)
      rw [val_add nBound qBound, Fin.val_add, valAddOne motBound] at sum
      have yes : hit = true := by
        rw [value, total, var]
        simp only [total, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        omega
      have entry := bvar_at set names live (start := 136) (x := 133) (by decide) (by decide) (by decide)
      have snoc := View.array_snoc set.store live (start := 52) (prior := 45) (entry := 136)
        (by decide) (by decide) (by decide) (by decide)
      rw [yes, ite_eq_left rfl]
      simp only [readTerms, snoc, List.map_append, List.map_cons, List.map_nil]
      exact congrArg (fun x => _ ++ [x]) entry
    · change [cell r.cur 52, cell r.cur 91, cell r.cur 129, cell r.cur 113, 1 + cell r.cur 126,
        cell r.cur 45] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have qBound := live.natBound (col := 126) (by decide)
      have before := le_at live (x := cell r.cur 126) (y := cell r.cur 113) (lo := 148) (hi := 149)
        (e := c 113 +ₑ (c 126 *ₑ k (-1))) qBound (by decide) (by simp only [total]; grind)
      refine minors_step look qBound
        (npIotaFrame_of_request set checked look block (live.request (bus := 386)
          (message := [c 52, c 91, c 129, c 119, c 77, c 59, c 141]) (by decide)))
        (ih _ (by rw [← rank, valAddOne qBound]; exact Nat.lt_succ_self _)
          (live.request (bus := 387) (message := [c 52, c 91, c 129, c 113, c 126, c 45]) (by decide)) rfl)
        (live.request (bus := 8) (message := [c 119, c 126, c 68]) (by decide))
        (live.request (bus := 201) (message := [c 68, c 116, c 84, c 132]) (by decide))
        (live.request (bus := 15) (message := [c 132, c 101, c 94]) (by decide)) ?_
      intro hit value
      have var := bvar_at set names live (start := 101) (x := 110) (by decide) (by decide) (by decide)
      have no : hit = false := by
        rw [value, total, var]
        simp only [total, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact .inl (by omega)
      simp [no, total]
    · change [cell r.cur 29, cell r.cur 68, cell r.cur 106, cell r.cur 90, 1 + cell r.cur 103,
        cell r.cur 22] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have qBound := live.natBound (col := 103) (by decide)
      have motBound := live.natBound (col := 90) (by decide)
      have nBound := live.natBound (col := 93) (by decide)
      have mBound := live.natBound (col := 87) (by decide)
      have after := lt_at live (x := cell r.cur 90) (y := cell r.cur 103) (lo := 125) (hi := 126)
        (e := (k (-1) +ₑ (c 90 *ₑ k (-1))) +ₑ c 103) motBound (by decide) (by simp only [total]; grind)
      refine minors_step look qBound
        (npIotaFrame_of_request set checked look block (live.request (bus := 386)
          (message := [c 29, c 68, c 106, c 96, c 54, c 36, c 118]) (by decide)))
        (ih _ (by rw [← rank, valAddOne qBound]; exact Nat.lt_succ_self _)
          (live.request (bus := 387) (message := [c 29, c 68, c 106, c 90, c 103, c 22]) (by decide)) rfl)
        (live.request (bus := 8) (message := [c 96, c 103, c 45]) (by decide))
        (live.request (bus := 201) (message := [c 45, c 93, c 61, c 109]) (by decide))
        (live.request (bus := 15) (message := [c 109, c 78, c 71]) (by decide)) ?_
      intro hit value
      have var := bvar_at set names live (start := 78) (x := 87) (by decide) (by decide) (by decide)
      have test := live.test
        (value := (((k 1 +ₑ c 87) +ₑ c 90) +ₑ (c 93 *ₑ k (-1))) +ₑ (c 103 *ₑ k (-1)))
        (bit := 127) (inverse := 128) (by decide)
      have clear := live.poly (e := c 127) (by decide)
      change cell r.cur 127 = 0 at clear
      have no : hit = false := by
        rw [value, total, var]
        simp only [total, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        right
        intro same
        have sum : (1 + cell r.cur 90) + cell r.cur 87 = cell r.cur 93 + cell r.cur 103 := by
          apply Fin.ext
          rw [val_add nBound qBound, Fin.val_add, valAddOne motBound]
          omega
        rw [ite_eq_left (by simp only [total]; grind), clear] at test
        exact absurd test (by decide)
      simp [no, total]
    · change [cell r.cur 52, cell r.cur 91, cell r.cur 126, cell r.cur 110, 1 + cell r.cur 123,
        cell r.cur 45] = _ at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have qBound := live.natBound (col := 123) (by decide)
      refine minors_step look qBound
        (npIotaFrame_of_request set checked look block (live.request (bus := 386)
          (message := [c 52, c 91, c 126, c 116, c 77, c 59, c 138]) (by decide)))
        (ih _ (by rw [← rank, valAddOne qBound]; exact Nat.lt_succ_self _)
          (live.request (bus := 387) (message := [c 52, c 91, c 126, c 110, c 123, c 45]) (by decide)) rfl)
        (live.request (bus := 8) (message := [c 116, c 123, c 68]) (by decide))
        (live.request (bus := 201) (message := [c 68, c 113, c 84, c 129]) (by decide))
        (live.request (bus := 15) (message := [c 129, c 101, c 94]) (by decide)) ?_
      intro hit value
      have test := live.test (value := c 102) (bit := 145) (inverse := 146) (by decide)
      have clear := live.poly (e := c 145) (by decide)
      change cell r.cur 145 = 0 at clear
      have no : hit = false := by
        rw [value]
        match same : readTerm names d traces (cell r.cur 101) with
        | .bvar m => exact absurd same (not_bvar set names live (start := 101) (by decide) (by
            intro zero
            rw [ite_eq_left (show total params r (c 102) = 0 from zero), clear] at test
            exact absurd test (by decide)) m)
        | .const _ _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
        | .proj _ _ _ => rfl
      simp [no, total]

end VLean.K.Nested.Iota
