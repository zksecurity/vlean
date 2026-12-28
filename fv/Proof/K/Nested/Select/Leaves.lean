import Proof.K.Nested.Select.Premises

/-! NpFieldRel (bus 321) and NpCanonLeaf (bus 322). -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle}

theorem get_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs j x : F} (sent : Unit events 8 [xs, j, x]) :
    (readA B d traces xs)[j.val]? = some (readE B d traces x) := by
  have found := lookupExpr (Arrays.get store.batch store.arrays checks.apart.infer.get sent
    (readExpr (Arrays.withLevels d traces) traces))
  change (Arrays.readArray (Arrays.withLevels d traces) traces xs)[j.val]? = _ at found
  simp [readA, readE, Shift.readTerms, Shift.readTerm, List.getElem?_map, found]

theorem dropL_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs n ys : F} (sent : Unit events 198 [xs, n, ys]) :
    readA B d traces ys = (readA B d traces xs).drop n.val := by
  have read := Tele.npDropL_of_request store checks.drop checks.apart.infer.concat sent
  simp only [readA, Shift.readTerms, read, List.map_drop]

theorem take_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {xs n ys : F} (sent : Unit events 197 [xs, n, ys]) :
    readA B d traces ys = (readA B d traces xs).take n.val := by
  have read := ArrayOps.takeReads store checks.apart.infer.take checks.apart.infer.concat sent
  simp only [readA, Shift.readTerms, read, List.map_take]

theorem erase_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {e out : F} (sent : Unit events 177 [e, out]) :
    readE B d traces out = (readE B d traces e).eraseFVarTys :=
  Apps.npErase_conLeche_of_request store checks.apart.infer.levels rfl checks.erase B.names sent

/-- Every NpFieldRel request denotes the comparison of two field types. -/
theorem npFieldRel_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkFieldRel key = true) {n i a b : F}
    (sent : Unit events 321 [n, i, a, b]) :
    fieldRelB n.val i.val (readE B d traces a) (readE B d traces b) = true := by
  induction rank : i.val using Nat.strong_induction_on generalizing i a b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 321 ≠ 2) sent
    simp only [fieldRelMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have left := Apart.spine_of_request (B := B) store checks.apart
        (live.request (bus := 15) (message := [c 33, c 58, c 70]) (by decide))
      have right := Apart.spine_of_request (B := B) store checks.apart
        (live.request (bus := 15) (message := [c 42, c 58, c 77]) (by decide))
      have lenA := (Apart.array_length (B := B) store live (start := 70) (by decide)).1
      have lenB := (Apart.array_length (B := B) store live (start := 77) (by decide)).1
      have same : cell r.cur 74 = cell r.cur 81 := live.column (rhs := c 81) (by decide)
      have dropA := dropL_of_request (B := B) store checks
        (live.request (bus := 198) (message := [c 70, c 67, c 51]) (by decide))
      have dropB := dropL_of_request (B := B) store checks
        (live.request (bus := 198) (message := [c 77, c 67, c 51]) (by decide))
      simp only [total] at left right dropA dropB lenA lenB
      simp only [fieldRelB, left.1, right.1, left.2, right.2, Bool.and_eq_true,
        beq_iff_eq, ← dropA, ← dropB, and_true, true_and]
      rw [lenA, lenB, same]
    · have read := Infer.forall_at B.names store live (start := 33) (dom := 42) (body := 51)
        (by decide) (by decide) (by decide) (by decide)
      have read' := Infer.forall_at B.names store live (start := 60) (dom := 42) (body := 69)
        (by decide) (by decide) (by decide) (by decide)
      have small := live.natBound (col := 78) (by decide)
      have pred : (-1 + cell r.cur 78 : F).val < 2 ^ 28 :=
        live.bound (s := ⟨c 29, .add (k (-1)) (c 78), 84, 85⟩) (by decide) live.live
      have step : (cell r.cur 78).val = (-1 + cell r.cur 78 : F).val + 1 := by
        have sum : 1 + (-1 + cell r.cur 78) = cell r.cur 78 := by grind
        exact (congrArg Fin.val sum).symm.trans (valAddOne pred)
      have rest := ih _ (step ▸ Nat.lt_succ_self _) (live.request (bus := 321)
        (message := [c 81, .add (k (-1)) (c 78), c 51, c 69]) (by decide)) rfl
      simp only [total] at rest
      simp only [readE] at rest ⊢
      rw [read, read', step]
      simp only [fieldRelB, beq_self_eq_true, Bool.true_and]
      exact rest

/-- Every NpCanonLeaf request computes a recursive field's canonical leaf. -/
theorem npCanonLeaf_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkCanonLeaf key = true) {base nF ty i tele bs l : F}
    (sent : Unit events 322 [base, nF, ty, i, tele, bs, l]) :
    canonLeaf base.val nF.val (readE B d traces ty) i.val tele.val =
      some (readA B d traces bs, readE B d traces l) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 322 ≠ 2) sent
  simp only [canonLeafMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have erased := erase_of_request (B := B) store checks
    (live.request (bus := 177) (message := [c 86, c 74]) (by decide))
  have vars := Tele.npFvarSeq_of_request store checks.fvars checks.apart.infer.levels rfl B.names
    (live.request (bus := 206) (message := [c 40, c 47]) (by decide))
  have len := (Apart.array_length (B := B) store live (start := 40) (by decide)).1
  have count : cell r.cur 44 = cell r.cur 62 := live.column (rhs := c 62) (by decide)
  have doms := (Tele.npPiDomsWith_of_request store checks.domains checks.apart.infer.concat
    checks.apart.infer.one B.names
    (live.request (bus := 204) (message := [c 40, c 74, c 104, c 65]) (by decide))).1
  have entry := get_of_request (B := B) store checks
    (live.request (bus := 8) (message := [c 104, c 50, c 95]) (by decide))
  have strip := Tele.npStrip_of_request store checks.strip checks.apart.infer.concat B.names
    (live.request (bus := 199) (message := [c 95, c 83, c 33, c 53]) (by decide))
  simp only [total] at erased vars doms entry strip len
  simp only [readE, readA] at *
  rw [len, count] at vars
  rw [vars, erased] at doms
  unfold canonLeaf cfvs
  rw [doms]
  simp only [Option.bind_eq_bind, Option.bind_some, List.getD_eq_getElem?_getD, entry, Option.getD_some]
  exact strip

end VLean.K.Nested.Select
