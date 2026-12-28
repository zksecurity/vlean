import Proof.K.Judgment.Grouped.EtaMajor

/-! The fields of a structure eta expansion: `Rule::eta_fields` in
`crates/vlean-circuit/src/rule/structure.rs`.

AIRs 195 and 196 are the providers of bus 89. The message is the
inductive, the expanded term, the array of fields, the exact flag and the
rank. `fields-nil` provides the empty array. `fields-snoc` extends an
array that it requests at a smaller rank by one value, which is compared
with the projection of the term at the length of that array: the two
identifiers are equal where the exact flag is set, and where they differ
the row requests their strict DefEq at a smaller rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `fields-nil`. Fields a 1, ind 10, exact 34, fields 37, rank 44. -/
def fieldsNil : Projection.Member where
  air := 195
  mult := 49
  message := [c 10, c 1, c 37, c 34, c 44]
  reqs := [.request 5 (List.range' 37 7) (c 0), equalWhen 0 38 (k 0)]

/-- `fields-snoc`. Fields a 1, ind 10, exact 34, fields 37, prior 44,
projection 51, value 60, rank 69. Column 77 is the exact flag on a live
row. The optional DefEq has its indicator at 78, its gate at 80 and its
rank at 81. -/
def fieldsSnoc : Projection.Member where
  air := 196
  mult := 84
  message := [c 10, c 1, c 37, c 34, c 69]
  reqs := [.split (c 0) (c 69) 70 71, .request 5 (List.range' 44 7) (c 0),
    .request 89 [10, 1, 44, 34, 74] (c 0), Rule.smaller 69 74,
    .zero (c 0 *ₑ c 34 -ₑ c 77), equalWhen 77 51 (c 60)] ++
    Projection.snocReqs 37 44 60 ++ Projection.projReqs 51 10 (c 48) 1 ++
    Rule.optional 51 60 78 80 69 81
  sends := [⟨21, [c 51, c 60, k 1, c 81], c 80, 1⟩]

/-- AIRs 195 and 196 are the only providers of bus 89. -/
def checkEtaFields (key : OracleCircuit) : Bool :=
  Projection.checkMembers key 89 [fieldsNil, fieldsSnoc]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- A unit request on bus 89 below its rank: every field is the projection
of the term at its position, up to strict DefEq, and equal to it where the
exact flag is set. -/
theorem readsEtaFields (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranks : checkEtaRanks key = true) (inventory : checkEtaFields key = true) :
    ReadsEtaFields key params pvs traces events d Γ := by
  intro ind a fields exact rank sent below
  induction size : rank.val using Nat.strong_induction_on
    generalizing ind a fields exact rank with
  | ind _ ih =>
    subst size
    obtain ⟨m, mem, r, received⟩ := Projection.receive store.batch (by decide) inventory sent
    have message := received.message
    have h := received.checked
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [fieldsNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true]
        at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      rw [Projection.nilAt h store (start := 37) (by decide) (by decide)]
      exact .eta_fields_nil
    · simp only [fieldsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true]
        at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have own : (cell r.cur 69).val < 2 ^ 28 :=
        h.splitAt (gate := c 0) (value := c 69) (lo := 70) (hi := 71) (by decide) h.live
      have snoc : Arrays.readArray d traces (cell r.cur 37) =
          Arrays.readArray d traces (cell r.cur 44) ++ [readExpr d traces (cell r.cur 60)] :=
        Projection.snocAt h store (start := 37) (prior := 44) (entry := 60) (by decide)
      have priorLen : (Arrays.readArray d traces (cell r.cur 44)).length =
          (cell r.cur 48).val :=
        (Projection.lengthAt h store (start := 44) (by decide)).1
      have proj : readExpr d traces (cell r.cur 51) = .proj (d.slot (cell r.cur 10))
          (cell r.cur 48).val (readExpr d traces (cell r.cur 1)) :=
        Projection.projAt h store (start := 51) (slot := 10) (index := c 48) (target := 1)
          (by decide)
      -- The earlier fields, requested at a smaller rank.
      have previousSent : ((89, [cell r.cur 10, cell r.cur 1, cell r.cur 44, cell r.cur 34,
          cell r.cur 74]), (1 : F)) ∈ events :=
        h.requestAt (bus := 89) (cols := [10, 1, 44, 34, 74]) (gate := c 0) (by decide) h.live
      have previousLt : (cell r.cur 74).val < (cell r.cur 69).val :=
        Projection.childLt h own
          (Projection.ranked_request store.batch (List.all_eq_true.mp ranks 89 (by decide))
            (by decide) (pre := [cell r.cur 10, cell r.cur 1, cell r.cur 44, cell r.cur 34])
            previousSent).1 (by decide)
      have previous := ih _ previousLt previousSent (Projection.weaken below previousLt.le) rfl
      rw [snoc]
      refine .eta_fields_snoc _ _ previous ?_ ?_
      · intro isExact
        have one : cell r.cur 34 = 1 := of_decide_eq_true isExact
        have flag : cell r.cur 77 = 1 := by
          have zero := h.zeroAt (poly := c 0 *ₑ c 34 -ₑ c 77) (by decide)
          simp only [total, h.live, one] at zero
          grind
        have same : cell r.cur 51 = cell r.cur 60 :=
          h.equalAt (gate := 77) (col := 51) (rhs := c 60) (by decide) flag
        rw [priorLen, ← proj, same]
      · intro different
        have ids : cell r.cur 51 ≠ cell r.cur 60 := by
          intro same
          apply different
          rw [priorLen, ← proj, same]
        have opt := Projection.optionalAt h (x := 51) (y := 60) (indicator := 78) (gate := 80)
          (parent := 69) (child := 81) (by decide) own ids
        have premise : ((21, [cell r.cur 51, cell r.cur 60, 1, cell r.cur 81]), (1 : F)) ∈
            events := by
          simpa only [emit, List.map_cons, List.map_nil, total, opt.1] using
            received.sends ⟨21, [c 51, c 60, k 1, c 81], c 80, 1⟩ (by decide)
        obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
          (pre := [cell r.cur 51, cell r.cur 60, if (true : Bool) then 1 else 0]) (by decide)
          premise
        have equal : DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 51))
            (readExpr d traces (cell r.cur 60)) true :=
          below.defeq (opt.2 bound) provider
        rw [priorLen, ← proj]
        exact equal

end VLean.K.Judgment.Grouped
