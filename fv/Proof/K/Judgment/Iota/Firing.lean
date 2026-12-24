import Proof.K.Judgment.Iota.Shared

/-! The firing case of `red-iota` and `red-iota-succ`, and the two rows.
A Boolean flag selects a positive former or a certificate of the
constructor application. Either premise has a rank below the row's. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}
  {m : Cols} {extra : List Requirement} {inst : List Interaction}

/-- The selected premise of the row gives the firing case of its Core row. -/
theorem Cols.firingCase (h : Rule.Active (m.layout extra inst) params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur m.rank).val)
    (firing : ReadsFiring key params pvs traces events d Γ (cell r.cur m.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur m.rank).val)
    (facts : Facts Γ m d traces r) {s : Choice}
    (mem : ∀ q ∈ m.choice s, q ∈ (m.layout extra inst).reqs) :
    Recursive.FiringCase Γ.1 Γ.2 (Recursive.Full Γ.1 Γ.2) (m.row d traces r) := by
  have ctorOf := reads.rules.ctorOf (request h (cols := [m.ctor, s.family, s.ordinal])
    (mem _ (by simp [Cols.choice])))
  have bool := h.checked.zeroAt (poly := c 0 *ₑ (c s.flag *ₑ (k (-1) +ₑ c s.flag)))
    (mem _ (by simp [Cols.choice]))
  have positive := h.checked.zeroAt
    (poly := c 0 *ₑ (k 1 +ₑ c s.flag *ₑ k (-1)) -ₑ c s.positive) (mem _ (by simp [Cols.choice]))
  have checked := h.checked.zeroAt (poly := c 0 *ₑ c s.flag -ₑ c s.checked)
    (mem _ (by simp [Cols.choice]))
  simp only [total] at bool positive checked
  rw [h.checked.live] at bool positive checked
  have flag : cell r.cur s.flag = 0 ∨ cell r.cur s.flag = 1 := by
    rcases (babyBear_mul_eq_zero _ _).mp (show cell r.cur s.flag * (-1 + cell r.cur s.flag) = 0 by
      grind) with off | on
    · exact .inl off
    · exact .inr (by grind)
  rcases flag with off | on
  · have enabled : cell r.cur s.positive = 1 := by
      rw [off] at positive
      grind
    have former : ((157, [cell r.cur s.family, cell r.cur s.rank]), (1 : F)) ∈ events :=
      h.checked.requestAt (gate := c s.positive) (cols := [s.family, s.rank])
        (mem _ (by simp [Cols.choice])) enabled
    obtain ⟨bound, law⟩ := firing.formerPositive former
    obtain ⟨lt, earlier⟩ := below h ih (gate := c s.positive) (child := s.rank)
      (mem (.split (c s.positive) (Rule.gap m.rank s.rank) (s.rank+1) (s.rank+2))
        (by simp [Cols.choice])) enabled bound
    obtain ⟨_, _, _, _, _, familyType, tail, pos⟩ := law lt.le earlier
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, ctorOf, facts.ctorData, facts.constType,
      facts.piTail, familyType, tail, pos⟩
  · have enabled : cell r.cur s.checked = 1 := by
      rw [on] at checked
      grind
    have certificate : ((160, [cell r.cur m.recursor, cell r.cur m.us, cell r.cur m.before,
        cell r.cur m.ctor, cell r.cur s.family, cell r.cur (m.ctorHead+3),
        cell r.cur m.ctorPrefix, cell r.cur m.ctorArgs, cell r.cur m.indices,
        cell r.cur m.ctorRank, cell r.cur s.rank]), (1 : F)) ∈ events :=
      h.checked.requestAt (gate := c s.checked)
        (cols := [m.recursor, m.us, m.before, m.ctor, s.family, m.ctorHead+3, m.ctorPrefix,
          m.ctorArgs, m.indices, m.ctorRank, s.rank]) (mem _ (by simp [Cols.choice])) enabled
    have slotReq := slotRead h (start := m.recursor) (Cols.spine_mem (by simp [Cols.spine]))
    obtain ⟨bound, law⟩ := firing.certificate certificate slotReq
    obtain ⟨lt, earlier⟩ := below h ih (gate := c s.checked) (child := s.rank)
      (mem (.split (c s.checked) (Rule.gap m.rank s.rank) (s.rank+3) (s.rank+4))
        (by simp [Cols.choice])) enabled bound
    obtain ⟨recInstance, dom, body, ct, ctorInstance, residual, vs, ps, domIndices,
      residualParams, residualIndices, hd, linst, peel, spine, len, levels, pairs, ctorType,
      ctorLinst, ctorPeel, indexed⟩ := law lt.le earlier
    rw [facts.before] at peel
    rw [facts.ctorArgs] at ctorPeel
    exact .inr ⟨_, _, _, _, _, recInstance, dom, body, ct, ctorInstance, residual, vs, ps,
      domIndices, residualParams, residualIndices, hd, ctorOf, facts.ctorData, facts.constType,
      facts.piTail, linst, peel, spine, len, levels, pairs, ctorType, ctorLinst, ctorPeel,
      indexed⟩

/-- `red-iota`: the major premise reduces to a constructor application and
the authenticated rule fires. When the constructor is the successor, the
major premise's record is a numeral. -/
theorem ordinary_row (h : Rule.Active ordinary params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur 250).val)
    (firing : ReadsFiring key params pvs traces events d Γ (cell r.cur 250).val)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 250).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 41)) (readExpr d traces (cell r.cur 50)) := by
  have facts := Cols.facts (m := ordinaryCols) h reads ih
  have step := optionalRed h reads.routing ih (s := ordinaryRed)
    (fun q mem => Cols.extra_mem (List.mem_append_left _ (List.mem_append_left _ mem)))
  have data := Cols.firingCase h reads firing ih facts (s := ordinaryChoice)
    (fun q mem => Cols.extra_mem (List.mem_append_left _ (List.mem_append_right _ mem)))
  have succ : Γ.1.natOpClass (ordinaryCols.row d traces r).ctorSlot = 15 →
      ∃ n, (ordinaryCols.row d traces r).major = .natLit n := by
    intro cls
    have natReq : ((147, [cell r.cur 118, cell r.cur 264, cell r.cur 265]), (1 : F)) ∈ events :=
      request h (cols := [118, 264, 265])
        (Cols.extra_mem (List.mem_append_right _ (by simp [ordinarySucc])))
    have value := natOp.natOpClass natReq (by
      intro zero
      have same : Γ.1.natOpClass (d.slot (cell r.cur 118)) = 15 := cls
      omega)
    have successor : cell r.cur 264 = 15 := Fin.ext (value.trans cls)
    have test := h.checked.zeroTestAt (gate := c 0) (value := k (-15) +ₑ c 264) (bit := 266)
      (inverse := 267)
      (fun q mem => Cols.extra_mem (List.mem_append_right _ (List.mem_append_left _ mem)))
      h.checked.live
    have bit : cell r.cur 266 = 1 := test.1 (by
      simp only [total]
      rw [successor]
      decide)
    have gate := h.checked.zeroAt (poly := c 0 *ₑ c 266 -ₑ c 268)
      (Cols.extra_mem (List.mem_append_right _ (by simp [ordinarySucc])))
    simp only [total] at gate
    rw [h.checked.live, bit] at gate
    have enabled : cell r.cur 268 = 1 := by grind
    have tag : cell r.cur 143 = 9 := h.checked.equalAt (gate := 268) (col := 143) (rhs := k 9)
      (Cols.extra_mem (List.mem_append_right _ (by simp [ordinarySucc]))) enabled
    obtain ⟨row, same, kind, _⟩ := reads.store.read_ctor
      (h.expr (i := 142)
        (Cols.spine_mem (m := ordinaryCols) (by simp [Cols.spine, ordinaryCols]))).fields
    have literal : ∃ n, readExpr d traces (cell r.cur 142) = .natLit n :=
      ⟨_, by simpa [construct, kind, tag, Primitive.Literal.expr] using same⟩
    exact literal
  exact .step _ (.iota (.red_iota _ _ _ facts.pre step facts.pub succ facts.ctor facts.fire data
    facts.closed)) (fun _ premise => premise)

/-- `red-iota-succ`: the constructor is the successor and the reduced
major premise carries its NatSafe evidence at a smaller rank. -/
theorem successor_row (h : Rule.Active successor params events r)
    (reads : Reads key params pvs heights traces events d Γ (cell r.cur 259).val)
    (firing : ReadsFiring key params pvs traces events d Γ (cell r.cur 259).val)
    (safe : ReadsNatSafe key params pvs traces events d Γ)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 259).val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 259).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 41)) (readExpr d traces (cell r.cur 50)) := by
  have facts := Cols.facts (m := succCols) h reads ih
  have step := optionalRed h reads.routing ih (s := succRed)
    (fun q mem => Cols.extra_mem (List.mem_append_left _ (List.mem_append_left _ mem)))
  have data := Cols.firingCase h reads firing ih facts (s := succChoice)
    (fun q mem => Cols.extra_mem (List.mem_append_left _ (List.mem_append_right _ mem)))
  have natReq : ((147, [cell r.cur 118, cell r.cur 273, cell r.cur 274]), (1 : F)) ∈ events :=
    request h (cols := [118, 273, 274])
      (Cols.extra_mem (List.mem_append_right _ (by simp [succSafe])))
  have cls : cell r.cur 273 = 15 :=
    h.col (v := k 15) (Cols.extra_mem (List.mem_append_right _ (by simp [succSafe])))
  rw [cls] at natReq
  have dataReq : ((85, [cell r.cur 118, cell r.cur (succCols.ctorPrefix+4),
      cell r.cur (succCols.fields+4), cell r.cur succCols.ctorRank]), (1 : F)) ∈ events :=
    request h (cols := [118, succCols.ctorPrefix+4, succCols.fields+4, succCols.ctorRank])
      (Cols.constructor_mem (m := succCols) (by simp [Cols.constructor, succCols]))
  have succ := reads.rules.successor natReq dataReq
  have safeReq : ((149, [cell r.cur 151, cell r.cur 160, cell r.cur 275]), (1 : F)) ∈ events :=
    request h (cols := [151, 160, 275])
      (Cols.extra_mem (List.mem_append_right _ (by simp [succSafe])))
  obtain ⟨bound, law⟩ := safe safeReq
  obtain ⟨lt, earlier⟩ := below h ih (gate := c 0) (child := 275)
    (show Rule.smaller 259 275 ∈ successor.reqs from
      Cols.extra_mem (List.mem_append_right _ (by simp [succSafe]))) h.checked.live bound
  have safety := law earlier (fun less req => stuck (less.trans lt) req)
  exact .step _ (.iota (.red_iota_succ _ _ _ _ facts.pre step facts.pub succ safety facts.ctor
    facts.fire data facts.closed)) (fun _ premise => premise)

end VLean.K.Judgment.Iota
