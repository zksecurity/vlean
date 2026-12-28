import Proof.K.Judgment.Grouped.Premises

/-! `red-delta-nat-left` and `red-delta-nat-right`, members 0 and 1 of
AIR 234. Both unfold a pinned binary primitive applied to two arguments.
The optional Red premises and the Stuck premise are unit requests of the
row at strictly smaller ranks. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- An optional Red premise as the presence flag of a Core rule. -/
theorem optional {a b : VLean.Expr} (h : Reduces Γ a b) :
    ∃ present : Bool, (present = true → Red Γ.1 Γ.2 a b) ∧ (present = false → a = b) := by
  rcases h with same | red
  · exact ⟨false, ⟨fun bad => Bool.noConfusion bad, fun _ => same⟩⟩
  · exact ⟨true, ⟨fun _ => red, fun bad => Bool.noConfusion bad⟩⟩

theorem deltaNatLeft_row (h : Active params events deltaNatLeft r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranges : Normal.checkStuckRanks key = true)
    (types : Constants.checkDeclarationRanks key = true)
    (valuesAt : Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events)
    (inst : Constants.ReadsLInstS d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 131).val)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ (cell r.cur 131).val)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 131).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 131).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 56)) (readExpr d traces (cell r.cur 65)) := by
  obtain ⟨p, head, positive, binary, value, type, instantiate⟩ :=
    primitive_value (site := leftSite) (parent := 131) h store (by decide) (by decide)
      (by decide) (by decide) types valuesAt reader classes inst decl values earlier
  change readExpr d traces (cell r.cur 95) = .const (d.slot (cell r.cur 32)) [] at head
  have e := app_read h store (node := 56) (fn := 74) (arg := 23) (by decide) (by decide)
  have f := app_read h store (node := 74) (fn := 95) (arg := 14) (by decide) (by decide)
  have f' := app_read h store (node := 83) (fn := 113) (arg := 14) (by decide) (by decide)
  have e' := app_read h store (node := 65) (fn := 83) (arg := 23) (by decide) (by decide)
  have closed := Stuck.closed h store (subject := 56) (by decide) (by decide)
  have closed' := Stuck.closed h store (subject := 65) (by decide) (by decide)
  obtain ⟨present, first, firstSame⟩ := optional (Stuck.optionalRed h routing (site := leftRed)
    (by decide) (by decide) (by decide) (by decide) earlier)
  obtain ⟨neutral, isBit⟩ := Stuck.bit h (col := 92) (by decide)
  have sent : ((148, [cell r.cur 122, cell r.cur 92, cell r.cur 159]), (1 : F)) ∈ events :=
    h.request (message := [c 122, c 92, c 159]) (by decide)
  rw [isBit] at sent
  have halt := Stuck.stuckBelow h store.batch ranges (id := 122) (rank := 159) (gate := c 0)
    (by decide) (by decide) h.live sent stuckEarlier
  rw [e, f, head] at closed ⊢
  rw [e', f'] at closed' ⊢
  exact Recursive.baseFull (.red_delta_nat_left _ p _ _ _ _ _ neutral positive binary value
    type instantiate present first firstSame halt ⟨closed, closed'⟩)

theorem deltaNatRight_row (h : Active params events deltaNatRight r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranges : Normal.checkStuckRanks key = true)
    (types : Constants.checkDeclarationRanks key = true)
    (valuesAt : Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events)
    (inst : Constants.ReadsLInstS d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 149).val)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ (cell r.cur 149).val)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 149).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur 149).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 74)) (readExpr d traces (cell r.cur 83)) := by
  obtain ⟨p, head, positive, binary, value, type, instantiate⟩ :=
    primitive_value (site := rightSite) (parent := 149) h store (by decide) (by decide)
      (by decide) (by decide) types valuesAt reader classes inst decl values earlier
  change readExpr d traces (cell r.cur 113) = .const (d.slot (cell r.cur 50)) [] at head
  have e := app_read h store (node := 74) (fn := 92) (arg := 41) (by decide) (by decide)
  have f := app_read h store (node := 92) (fn := 113) (arg := 23) (by decide) (by decide)
  have f' := app_read h store (node := 101) (fn := 131) (arg := 23) (by decide) (by decide)
  have e' := app_read h store (node := 83) (fn := 101) (arg := 41) (by decide) (by decide)
  have closed := Stuck.closed h store (subject := 74) (by decide) (by decide)
  have closed' := Stuck.closed h store (subject := 83) (by decide) (by decide)
  obtain ⟨x, literal⟩ := nat_read store (h.expr (start := 14) (by decide))
    (h.column (col := 15) (rhs := k 9) (by decide))
  obtain ⟨firstPresent, first, firstSame⟩ := optional (Stuck.optionalRed h routing
    (site := rightFirst) (by decide) (by decide) (by decide) (by decide) earlier)
  obtain ⟨literalPresent, literalRed, literalSame⟩ := optional (Stuck.optionalRed h routing
    (site := rightLiteral) (by decide) (by decide) (by decide) (by decide) earlier)
  obtain ⟨secondPresent, second, secondSame⟩ := optional (Stuck.optionalRed h routing
    (site := rightSecond) (by decide) (by decide) (by decide) (by decide) earlier)
  change (literalPresent = true → Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 14)) _) at literalRed
  change (literalPresent = false → readExpr d traces (cell r.cur 14) = _) at literalSame
  rw [literal] at literalRed literalSame
  obtain ⟨neutral, isBit⟩ := Stuck.bit h (col := 110) (by decide)
  have sent : ((148, [cell r.cur 140, cell r.cur 110, cell r.cur 189]), (1 : F)) ∈ events :=
    h.request (message := [c 140, c 110, c 189]) (by decide)
  rw [isBit] at sent
  have halt := Stuck.stuckBelow h store.batch ranges (id := 140) (rank := 189) (gate := c 1)
    (by decide) (by decide) h.live sent stuckEarlier
  rw [e, f, head] at closed ⊢
  rw [e', f'] at closed' ⊢
  exact Recursive.baseFull (.red_delta_nat_right _ p _ _ _ _ _ _ x neutral positive binary
    value type instantiate firstPresent first firstSame literalPresent literalRed literalSame
    secondPresent second secondSame halt ⟨closed, closed'⟩)

end VLean.K.Judgment.Grouped
