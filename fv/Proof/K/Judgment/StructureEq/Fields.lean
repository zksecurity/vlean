import Proof.K.Judgment.StructureEq.Inventory

/-! The two providers of `Bus::EtaFields` (89), `Rule::eta_fields`. A step
requests the fields of the prefix at a strictly smaller rank and compares
the projection at the next index with the last field in eager mode, so
unit requests are interpreted by induction on the rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
open Projection (receive ranked_request nilAt snocAt lengthAt projAt optionalAt childLt weaken)
local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

/-- Interpretation of the unit requests on bus 89: the inductive, the
projected term, the fields and the exact flag. Each field is the projection
of the term at its index, by identity or by an eager comparison below the
rank of the request, and by identity when the flag is one. -/
def ReadsEtaFields (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind a fields exact rank : F}, ((89, [ind, a, fields, exact, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    StructureRows.EtaFields (DefEq Γ.1 Γ.2) (d.slot ind) (readExpr d traces a)
      (decide (exact = 1)) (Arrays.readArray d traces fields)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- Every unit request on the EtaFields bus is a derivation of the
specification's relation, with its comparisons taken below the requested
rank. -/
theorem readsEtaFields (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events) :
    ReadsEtaFields key params pvs traces events d Γ := by
  obtain ⟨members, ranks⟩ := fields_checked inventory
  intro ind a fields exact rank sent
  induction size : rank.val using Nat.strong_induction_on
    generalizing ind a fields exact rank with
  | ind _ ih =>
    subst size
    intro below
    obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
    have message := received.message
    have checked := received.checked
    simp only [StructureEq.fields, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [fieldsNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      rw [nilAt checked store (start := 37) (by decide) (by decide)]
      exact .eta_fields_nil
    · simp only [fieldsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
      have own := checked.splitAt (gate := c 0) (value := c 69) (lo := 70) (hi := 71)
        (by decide) checked.live
      have all := snocAt checked store (start := 37) (prior := 44) (entry := 60) (by decide)
      have length : (Arrays.readArray d traces (cell r.cur 44)).length = (cell r.cur 48).val :=
        (lengthAt checked store (start := 44) (by decide)).1
      have proj : readExpr d traces (cell r.cur 51) = .proj (d.slot (cell r.cur 10))
          (Arrays.readArray d traces (cell r.cur 44)).length (readExpr d traces (cell r.cur 1)) := by
        rw [length]
        exact projAt checked store (start := 51) (slot := 10) (index := c 48) (target := 1)
          (by decide)
      have prior : ((89, [cell r.cur 10, cell r.cur 1, cell r.cur 44, cell r.cur 34,
          cell r.cur 74]), (1 : F)) ∈ events :=
        checked.requestAt (bus := 89) (cols := [10, 1, 44, 34, 74]) (gate := c 0) (by decide)
          checked.live
      have lt := childLt checked own
        (ranked_request store.batch ranks (by decide)
          (pre := [cell r.cur 10, cell r.cur 1, cell r.cur 44, cell r.cur 34]) prior).1
        (by decide)
      have earlier := ih _ lt prior rfl (weaken below lt.le)
      rw [all]
      refine .eta_fields_snoc _ _ earlier ?_ ?_
      · intro isExact
        have flag : cell r.cur 34 = 1 := of_decide_eq_true isExact
        have product := checked.zeroAt (poly := .sub (.mul (c 0) (c 34)) (c 77)) (by decide)
        simp only [total, checked.live, flag] at product
        have on : cell r.cur 77 = 1 := by grind
        have same : cell r.cur 51 = cell r.cur 60 :=
          checked.equalAt (rhs := c 60) (by decide) on
        rw [← proj, same]
      · intro different
        have ids : cell r.cur 51 ≠ cell r.cur 60 := by
          intro same
          exact different (by rw [← proj, same])
        have opt := optionalAt checked (x := 51) (y := 60) (indicator := 78) (gate := 80)
          (parent := 69) (child := 81) (by decide) own ids
        have request : ((21, [cell r.cur 51, cell r.cur 60, 1, cell r.cur 81]), (1 : F)) ∈
            events := by
          simpa only [emit, total, List.map_cons, List.map_nil, opt.1] using
            (received.sends ⟨21, [c 51, c 60, v 1, c 81], c 80, 1⟩ (by decide))
        obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
          (pre := [cell r.cur 51, cell r.cur 60, 1]) (by decide) request
        have compared := below.defeq (mode := true) (opt.2 bound) provider
        change DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 51))
          (readExpr d traces (cell r.cur 60)) true at compared
        rw [proj] at compared
        exact compared

end VLean.K.Judgment.StructureEq
