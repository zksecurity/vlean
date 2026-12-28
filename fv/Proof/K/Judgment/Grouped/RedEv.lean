import Proof.K.Judgment.Grouped.Sides

/-! `defeq-red-ev`, member 10 of AIR 234: one reduction step on the left
followed by an optional DefEq tail, with the evaluation guards of
`Rule::reduction_sides` on the right side and the proof branch. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

private theorem zero_digits (xs : Arithmetic.Digits) (zero : Arithmetic.decode xs = 0) :
    xs = [] ∨ xs.getLast? = some 0 := by
  induction xs with
  | nil => exact .inl rfl
  | cons a xs ih =>
    simp [Arithmetic.decode, Arithmetic.base] at zero
    rcases ih (by omega) with rfl | last
    · right
      simpa using zero.1
    · cases xs with
      | nil => cases last
      | cons => exact .inr last

/-- A NAT record with a digit reads as a positive literal. -/
theorem positive_read (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (kind : tag = 9) (digit : x ≠ 0) : positiveLiteral (readExpr d traces i) := by
  obtain ⟨row, same, ht, hx, _⟩ := store.read_ctor sent
  subst hx
  have literal : readExpr d traces i =
      (d.readNat i (cell row 10) (Vector.ofFn fun j => cell row (102 + j.val))).val.expr := by
    simpa [construct, ht, kind] using same
  have length :=
    (d.readNat i (cell row 10) (Vector.ofFn fun j => cell row (102 + j.val))).property
  rw [literal]
  intro zero
  rcases zero_digits _ zero with empty | last
  · rw [empty] at length
    exact digit (Fin.ext length.symm)
  · exact (d.readNat i (cell row 10)
      (Vector.ofFn fun j => cell row (102 + j.val))).val.canonical last

/-- A record tagged SORT reads as the sort of its level. -/
theorem sort_record (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (kind : tag = 2) : readExpr d traces i = .sort (d.readLevel x) := by
  obtain ⟨row, same, ht, hx, _⟩ := store.read_ctor sent
  simpa [construct, ht, hx, kind] using same

theorem redEv_row (h : Active params events redEv r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levels : Levels.checkAir key = true) (levelReader : d.readLevel = Levels.read traces)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (safes : checkNatSafe key = true) (ranges : Normal.checkStuckRanks key = true)
    (normalRows : Normal.checkInventory key = true)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 102).val)
    (normals : Normal.Below (d.reading traces) Γ events (cell r.cur 102).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 102).val)
    {mode : Bool} (strictMode : mode = true → cell r.cur 107 = 1) :
    DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 32)) (readExpr d traces (cell r.cur 50))
      mode := by
  have live : cell r.cur 10 = 1 := h.live
  obtain ⟨strict, flag⟩ := flag_of h (field := 99) (gate := 107) (by decide) (by decide)
  obtain ⟨proof, proofFlag⟩ := flag_of h (field := 87) (gate := 117) (by decide) (by decide)
  -- The reduction step on the left.
  have stepSent : ((20, [cell r.cur 32, cell r.cur 41, cell r.cur 108]), (1 : F)) ∈ events :=
    h.request (message := [c 32, c 41, c 108]) (by decide)
  obtain ⟨stepBound, stepSupplies⟩ := routing.ranked (bus := 20)
    (pre := [cell r.cur 32, cell r.cur 41]) (by decide) stepSent
  have step : Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 32))
      (readExpr d traces (cell r.cur 41)) :=
    earlier.red (Stuck.smaller h (gate := c 10) (parent := 102) (rank := 108) (by decide)
      (by decide) h.live stepBound) stepSupplies
  -- The optional tail and its presence flag.
  obtain ⟨present, presentFlag, tail, atEnd⟩ : ∃ present : Bool,
      cell r.cur 113 = (if present then 1 else 0) ∧
      (present = true → DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 41))
        (readExpr d traces (cell r.cur 50)) strict) ∧
      (present = false →
        readExpr d traces (cell r.cur 41) = readExpr d traces (cell r.cur 50)) := by
    rcases optional_gate h (site := redTail) (by decide) with ⟨same, off⟩ | ⟨_, active⟩
    · exact ⟨false, off, fun bad => Bool.noConfusion bad,
        fun _ => congrArg (readExpr d traces) same⟩
    · refine ⟨true, active, fun _ => ?_, fun bad => Bool.noConfusion bad⟩
      have sent : ((21, [cell r.cur 41, cell r.cur 50, cell r.cur 107, cell r.cur 114]),
          (1 : F)) ∈ events :=
        Stuck.gated_request h (gate := c 113) (bus := 21)
          (msg := [c 41, c 50, c 107, c 114]) (by decide) active
      rw [flag] at sent
      obtain ⟨bound, supplies⟩ := routing.ranked (bus := 21)
        (pre := [cell r.cur 41, cell r.cur 50, if strict then 1 else 0]) (by decide) sent
      have on : total params r (c 10 *ₑ c 113) = 1 := by
        simp only [total, live, Fin.one_mul]
        exact active
      exact earlier.defeq (Stuck.smaller h (gate := c 10 *ₑ c 113) (parent := 102)
        (rank := 114) (by decide) (by decide) on bound) supplies
  have terminalProof : proof = true → present = false := by
    intro isProof
    subst isProof
    have zero := Stuck.gated_zero h (gate := c 117) (e := complement 113 -ₑ k 1) (by decide)
      proofFlag
    simp only [total, complement] at zero
    rw [presentFlag] at zero
    cases present with
    | false => rfl
    | true => exact absurd zero (by decide)
  have unusedFull : ¬(present = false ∧ proof = false) →
      readExpr d traces (cell r.cur 59) = readExpr d traces (cell r.cur 50) := by
    intro used
    have enabled : total params r (c 113 +ₑ c 117) = 1 := by
      simp only [total]
      rw [presentFlag, proofFlag]
      cases present <;> cases proof
      · exact absurd ⟨rfl, rfl⟩ used
      · decide
      · decide
      · exact absurd (terminalProof rfl) (by decide)
    exact congrArg (readExpr d traces)
      (Stuck.gated_column h (gate := c 113 +ₑ c 117) (rhs := c 50) (col := 59) (by decide)
        enabled)
  have toFull := Stuck.optionalRed h routing (site := redFull) (parent := 102) (Γ := Γ)
    (d := d) (by decide) (by decide) (by decide) (by decide) earlier
  -- The class of the reduced right side.
  have cls := SubjectSite.classified (site := redSubject) h store reader classes natOp
    (by decide) (by decide)
  change Classified Γ.1 (readExpr d traces (cell r.cur 59)) (cell r.cur 170)
    (cell r.cur 172) at cls
  -- A positive literal on the left.
  have aRecord := (h.expr (start := 32) (by decide)).fields
  have natTag := h.tag (col := 33) (bit := 174) (inverse := 175) (tag := 9) (by decide)
  have digitTest := h.test (value := c 34) (bit := 176) (inverse := 177) (by decide)
  have positive := prod_eq h (x := c 174) (y := complement 176) (out := 178) (by decide)
  simp only [total, complement] at positive
  have literal : ¬positiveLiteral (readExpr d traces (cell r.cur 32)) → cell r.cur 178 = 0 := by
    intro negative
    by_cases nat : cell r.cur 33 = 9
    · by_cases digit : cell r.cur 34 = 0
      · rw [positive, digitTest.trans (ite_eq_left digit),
          show ((1 : F) + 1 * (-1)) = 0 from by decide, Fin.mul_zero]
      · exact (negative (positive_read store aRecord nat digit)).elim
    · rw [positive, natTag.2 nat, Fin.zero_mul]
  have closedFull := closed_test h store (subject := 59) (bit := 180) (by decide) (by decide)
  have primFinal := prod_eq h (x := redFinal) (y := c 170 +ₑ c 172) (out := 173) (by decide)
  have offset := prod_eq h (x := c 172) (y := c 178) (out := 179) (by decide)
  have lazyOpen := prod_eq h (x := complement 107) (y := complement 180) (out := 182)
    (by decide)
  have guarded := prod_eq h (x := redFinal) (y := (c 170 +ₑ c 172) +ₑ c 179 *ₑ k (-1))
    (out := 183) (by decide)
  have skipped := prod_eq h (x := c 183) (y := c 182) (out := 184) (by decide)
  simp only [total, redFinal, complement] at primFinal offset lazyOpen guarded skipped
  have safety := safe_premise h store routing safes ranges (site := redSafe) (parent := 102)
    (need := c 183 +ₑ c 184 *ₑ k (-1)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (needed := present = false ∧ proof = false ∧
      primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) ≠ 0 ∧
      ¬(primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) = 15 ∧
        positiveLiteral (readExpr d traces (cell r.cur 32))) ∧
      (strict = true ∨ (readExpr d traces (cell r.cur 59)).fvb = 0))
    (fun ⟨absent, noProof, prim, noOffset, evaluates⟩ => by
      subst absent noProof
      have noShift : cell r.cur 179 = 0 := by
        by_cases fifteen : primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) = 15
        · rw [offset, literal (fun pos => noOffset ⟨fifteen, pos⟩), Fin.mul_zero]
        · rw [offset, cls.unary, ite_eq_right fifteen, Fin.zero_mul]
      have sum : cell r.cur 170 + cell r.cur 172 = 1 := by
        rw [cls.binary, cls.unary]
        by_cases fifteen : primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) = 15
        · have other : ¬(primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) ≠ 0 ∧
              primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) ≠ 15) :=
            fun both => both.2 fifteen
          rw [ite_eq_right other, ite_eq_left fifteen]
          decide
        · have binary : primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) ≠ 0 ∧
              primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) ≠ 15 := ⟨prim, fifteen⟩
          rw [ite_eq_left binary, ite_eq_right fifteen]
          decide
      have first : cell r.cur 183 = 1 := by
        rw [guarded, presentFlag, proofFlag, sum, noShift]
        decide
      have second : cell r.cur 182 = 0 := by
        rw [lazyOpen, flag, closedFull]
        rcases evaluates with isStrict | isClosed
        · subst isStrict
          rw [show ((1 : F) + (if true = true then 1 else 0) * (-1)) = 0 from by decide,
            Fin.zero_mul]
        · rw [ite_eq_left isClosed, show ((1 : F) + 1 * (-1)) = 0 from by decide, Fin.mul_zero]
      simp only [total]
      rw [skipped, first, second]
      decide)
    earlier stuckEarlier
  have fullNormal : present = false ∧ proof = false ∧
      primitiveClass Γ.1 (readExpr d traces (cell r.cur 59)) = 0 →
      Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 59)) 2 := by
    rintro ⟨absent, noProof, zero⟩
    subst absent noProof
    refine normal_premise h store normalRows (gate := redFinal +ₑ c 173 *ₑ k (-1))
      (subject := 59) (rank := 191) (parent := 102) (by decide) (by decide) (by decide) ?_
      normals
    have none : cell r.cur 173 = 0 := by
      rw [primFinal, presentFlag, proofFlag, cls.binary, cls.unary, zero]
      decide
    simp only [total, redFinal]
    rw [presentFlag, proofFlag, none]
    decide
  -- The proof branch.
  have proofGate : proof = true → cell r.cur 117 = 1 := by
    intro isProof
    subst isProof
    exact proofFlag
  have proofOn : proof = true → total params r (c 10 *ₑ c 117) = 1 := by
    intro isProof
    simp only [total, live, proofGate isProof, Fin.one_mul]
  have proofNormal : proof = true →
      Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 50)) 1 := by
    intro isProof
    have sent : ((155, [cell r.cur 50, 1, cell r.cur 194]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 117) (bus := 155) (msg := [c 50, k 1, c 194])
        (by decide) (proofGate isProof)
    exact normals (Stuck.smaller h (gate := c 10 *ₑ c 117) (parent := 102) (rank := 194)
      (by decide) (by decide) (proofOn isProof)
      (Normal.rank_bound store.batch normalRows sent)) sent
  have proofType : proof = true → Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 50))
      (readExpr d traces (cell r.cur 14)) := by
    intro isProof
    have sent : ((19, [cell r.cur 50, cell r.cur 14, cell r.cur 197]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 117) (bus := 19) (msg := [c 50, c 14, c 197])
        (by decide) (proofGate isProof)
    exact Stuck.inferBelow h routing (gate := c 10 *ₑ c 117) (parent := 102) (id := 50)
      (ty := 14) (rank := 197) (by decide) (by decide) (proofOn isProof) sent earlier
  have typeSort : proof = true → Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 14))
      (readExpr d traces (cell r.cur 23)) := by
    intro isProof
    have sent : ((19, [cell r.cur 14, cell r.cur 23, cell r.cur 200]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 117) (bus := 19) (msg := [c 14, c 23, c 200])
        (by decide) (proofGate isProof)
    exact Stuck.inferBelow h routing (gate := c 10 *ₑ c 117) (parent := 102) (id := 14)
      (ty := 23) (rank := 200) (by decide) (by decide) (proofOn isProof) sent earlier
  have unusedSort : proof = false →
      readExpr d traces (cell r.cur 23) = readExpr d traces (cell r.cur 90) := by
    intro noProof
    subst noProof
    have enabled : total params r (complement 117) = 1 := by
      simp only [total, complement]
      rw [proofFlag]
      decide
    exact congrArg (readExpr d traces)
      (Stuck.gated_column h (gate := complement 117) (rhs := c 90) (col := 23) (by decide)
        enabled)
  have toSort := Stuck.optionalRed h routing (site := redSort) (parent := 102) (Γ := Γ)
    (d := d) (by decide) (by decide) (by decide) (by decide) earlier
  have sortNode : proof = true →
      readExpr d traces (cell r.cur 90) = .sort (d.readLevel (cell r.cur 80)) := by
    intro isProof
    have sent : ((3, [cell r.cur 90, cell r.cur 209, cell r.cur 210, cell r.cur 211,
        cell r.cur 212, cell r.cur 213, cell r.cur 214, cell r.cur 215, cell r.cur 216]),
        (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 117) (bus := 3)
        (msg := [c 90, c 209, c 210, c 211, c 212, c 213, c 214, c 215, c 216]) (by decide)
        (proofGate isProof)
    have tag : cell r.cur 209 = 2 :=
      Stuck.gated_column h (gate := c 117) (rhs := k 2) (col := 209) (by decide)
        (proofGate isProof)
    have level : cell r.cur 210 = cell r.cur 80 :=
      Stuck.gated_column h (gate := c 117) (rhs := c 80) (col := 210) (by decide)
        (proofGate isProof)
    rw [← level]
    exact sort_record store sent tag
  have propLevel : proof = true → d.readLevel (cell r.cur 80) = .zero := by
    intro isProof
    have sent : ((4, [cell r.cur 80, cell r.cur 217, cell r.cur 218, cell r.cur 219,
        cell r.cur 220, cell r.cur 221, cell r.cur 222]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 117) (bus := 4)
        (msg := [c 80, c 217, c 218, c 219, c 220, c 221, c 222]) (by decide)
        (proofGate isProof)
    have tag : cell r.cur 217 = 0 :=
      Stuck.gated_zero h (gate := c 117) (e := c 217) (by decide) (proofGate isProof)
    rw [tag] at sent
    exact Stuck.readLevelZero store levels levelReader sent
  have output : DefEqOutput (readExpr d traces (cell r.cur 32))
      (readExpr d traces (cell r.cur 50)) strict mode := by
    refine ⟨Stuck.closed h store (subject := 32) (by decide) (by decide),
      Stuck.closed h store (subject := 50) (by decide) (by decide), ?_⟩
    cases mode with
    | false => exact .inl rfl
    | true =>
      have on := strictMode rfl
      rw [flag] at on
      cases strict with
      | true => exact .inr rfl
      | false => exact absurd on (by decide)
  exact Recursive.baseFull (.defeq_red_ev _ _ _ (readExpr d traces (cell r.cur 59))
    (readExpr d traces (cell r.cur 71)) (readExpr d traces (cell r.cur 14))
    (readExpr d traces (cell r.cur 23)) (readExpr d traces (cell r.cur 90))
    (d.readLevel (cell r.cur 80)) strict mode proof present step tail atEnd terminalProof
    unusedFull toFull safety fullNormal proofNormal proofType typeSort unusedSort toSort
    sortNode propLevel output)

end VLean.K.Judgment.Grouped
