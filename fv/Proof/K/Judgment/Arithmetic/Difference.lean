import Proof.K.Judgment.Arithmetic.Shift
import Proof.K.Judgment.Arithmetic.Implicit

/-! The Red cases of AIR 222 (`group-natural-difference`). Those that end
in a sum, an equality of identifiers, empty literals or a NatLogic request
are here: `red-nat-sub`, `red-nat-sub-trunc`, `red-nat-beq-true`,
`red-nat-beq-less`, `red-nat-beq-greater`, `red-nat-shift-left-zero`,
`red-nat-land`, `red-nat-lor` and `red-nat-xor`. The three shift cases with
a shift count are in `Shift`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open Core.Arithmetic Core.Primitive
open Application (Store ExprRequest)
open LevelNorm (Split on eq need natural)
open Normal (Active record)
open Stuck (OptionalRed child boolPoly)
open LiteralTyping (pinned ReadsPin)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

variable (store : Store key params pvs heights traces events d)
  (literals : Literals.checkInventory key = true)
  (ranks : Constants.checkDeclarationRanks key = true)
  (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
  (routing : Routing key params pvs traces events)
  (reads : RowReads params d Γ.1 traces events)

include store literals ranks levels routing reads in
/-- `red-nat-sub`: `Nat.sub a b` reduces to the bounded literal whose sum
with the literal of `b` is the literal of `a`. -/
theorem sub_row (h : Active params events sub r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := plainHeader 0 1040) h store literals
    ranks levels routing (reads.operator (cls := 1) (start := 1040) rfl) decl ih
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 99)
    (by decide) (by decide) (by decide)
  have total := sum h reads (ia := 21) (ib := 99) (iv := 12) (g := ⟨23, 101, 14, 172⟩)
    ops.litB ops.lenB ops.boundB vRead vLen vBound ops.litA ops.lenA ops.boundA
    (by decide) (by decide) (by decide)
  exact ops.red vRead fun cl => .red_nat_sub _ _ _ _ _ _ _ x y v bounded ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips total cl

include store literals ranks levels routing reads in
/-- `red-nat-sub-trunc`: `Nat.sub a b` reduces to the literal without limbs
when the literal of `a` plus a nonzero gap is the literal of `b`. -/
theorem subTrunc_row (h : Active params events subTrunc r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 144).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 144).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := differenceHeader 1 90 99 108 126 135 144 1040) h store literals ranks levels
      routing (reads.operator (cls := 1) (start := 1040) rfl) decl ih
  obtain ⟨v, vRead, vLen, _, bounded⟩ := boundedResult h store literals reads (out := 99)
    (by decide) (by decide) (by decide)
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ :=
    literal h store literals (start := 117) (by decide) (by decide)
  have zero : v.digits.length = 0 :=
    vLen.trans (congrArg Fin.val (h.poly (e := c 101) (by decide) : cell r.cur 101 = 0))
  have positive : 0 < gap.digits.length := gapLen ▸ nonzero h (col := 119) (low := 181) (by decide)
  have total := sum h reads (ia := 12) (ib := 117) (iv := 21) (g := ⟨14, 119, 23, 183⟩)
    ops.litA ops.lenA ops.boundA gapRead gapLen gapBound ops.litB ops.lenB ops.boundB
    (by decide) (by decide) (by decide)
  exact ops.red vRead fun cl => .red_nat_sub_trunc _ _ _ _ _ _ _ x y v gap bounded ops.address
    ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips zero positive
    total cl

include store literals ranks levels routing reads in
/-- `red-nat-beq-true`: `Nat.beq a b` reduces to `Bool.true` when both
operands have the literal of one identifier. -/
theorem beqTrue_row (h : Active params events beqTrue r)
    (truePin : ReadsPin params d events Γ.1 624 fun slot => Γ.1.boolCtorAddress slot = some true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 168).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 168).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := differenceHeader 2 90 99 108 117 159 168 1008) h store literals ranks levels
      routing (reads.operator (cls := 7) (start := 1008) rfl) decl ih
  have result : readExpr d traces (cell r.cur 99) = .const (d.slot (cell r.cur 126)) [] :=
    constant h store levels (p := beqTrueResult) (by decide) (by decide)
  have resultDecl : Γ.1.constType (d.slot (cell r.cur 126)) 0
      (readExpr d traces (cell r.cur 150)) (cell r.cur 220).val :=
    pinnedDeclared h store.batch ranks (p := beqTrueResult) (parent := 168)
      (by decide) (by decide) (by decide) decl ih
  have boolAddress := truePin.read
    (address h (slot := 126) (pin := 624) (by decide)) resultDecl
  have ids : cell r.cur 12 = cell r.cur 21 := h.column (rhs := c 21) (by decide)
  have same : x.expr = y.expr :=
    ops.litA.symm.trans ((congrArg (readExpr d traces) ids).trans ops.litB)
  exact ops.red result fun cl => .red_nat_beq_true _ _ _ _ _ _ _ x y ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ _ boolAddress resultDecl
    same cl

include store literals ranks levels routing reads in
/-- `red-nat-beq-less`: `Nat.beq a b` reduces to `Bool.false` when the
literal of `a` plus a nonzero gap is the literal of `b`. -/
theorem beqLess_row (h : Active params events beqLess r)
    (falsePin : ReadsPin params d events Γ.1 656 fun slot => Γ.1.boolCtorAddress slot = some false)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 177).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 177).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := beqFalseHeader 3) h store literals
    ranks levels routing (reads.operator (cls := 7) (start := 1008) rfl) decl ih
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ :=
    literal h store literals (start := 117) (by decide) (by decide)
  have result : readExpr d traces (cell r.cur 99) = .const (d.slot (cell r.cur 135)) [] :=
    constant h store levels (p := beqFalseResult) (by decide) (by decide)
  have resultDecl : Γ.1.constType (d.slot (cell r.cur 135)) 0
      (readExpr d traces (cell r.cur 159)) (cell r.cur 229).val :=
    pinnedDeclared h store.batch ranks (p := beqFalseResult) (parent := 177)
      (by decide) (by decide) (by decide) decl ih
  have boolAddress := falsePin.read
    (address h (slot := 135) (pin := 656) (by decide)) resultDecl
  have positive : 0 < gap.digits.length := gapLen ▸ nonzero h (col := 119) (low := 232) (by decide)
  have total := sum h reads (ia := 12) (ib := 117) (iv := 21) (g := ⟨14, 119, 23, 234⟩)
    ops.litA ops.lenA ops.boundA gapRead gapLen gapBound ops.litB ops.lenB ops.boundB
    (by decide) (by decide) (by decide)
  exact ops.red result fun cl => .red_nat_beq_less _ _ _ _ _ _ _ x y ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ _ boolAddress resultDecl
    gap positive total cl

include store literals ranks levels routing reads in
/-- `red-nat-beq-greater`: `Nat.beq a b` reduces to `Bool.false` when the
literal of `b` plus a nonzero gap is the literal of `a`. -/
theorem beqGreater_row (h : Active params events beqGreater r)
    (falsePin : ReadsPin params d events Γ.1 656 fun slot => Γ.1.boolCtorAddress slot = some false)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 177).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 177).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := beqFalseHeader 11) h store literals
    ranks levels routing (reads.operator (cls := 7) (start := 1008) rfl) decl ih
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ :=
    literal h store literals (start := 117) (by decide) (by decide)
  have result : readExpr d traces (cell r.cur 99) = .const (d.slot (cell r.cur 135)) [] :=
    constant h store levels (p := beqFalseResult) (by decide) (by decide)
  have resultDecl : Γ.1.constType (d.slot (cell r.cur 135)) 0
      (readExpr d traces (cell r.cur 159)) (cell r.cur 229).val :=
    pinnedDeclared h store.batch ranks (p := beqFalseResult) (parent := 177)
      (by decide) (by decide) (by decide) decl ih
  have boolAddress := falsePin.read
    (address h (slot := 135) (pin := 656) (by decide)) resultDecl
  have positive : 0 < gap.digits.length := gapLen ▸ nonzero h (col := 119) (low := 232) (by decide)
  have total := sum h reads (ia := 21) (ib := 117) (iv := 12) (g := ⟨23, 119, 14, 234⟩)
    ops.litB ops.lenB ops.boundB gapRead gapLen gapBound ops.litA ops.lenA ops.boundA
    (by decide) (by decide) (by decide)
  exact ops.red result fun cl => .red_nat_beq_greater _ _ _ _ _ _ _ x y ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ _ boolAddress resultDecl
    gap positive total cl

include store literals ranks levels routing reads in
/-- `red-nat-shift-left-zero`: `Nat.shiftLeft a b` reduces to the literal
without limbs when the literal of `a` has none. -/
theorem shiftLeftZero_row (h : Active params events shiftLeftZero r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := plainHeader 6 1328) h store literals
    ranks levels routing (reads.operator (cls := 12) (start := 1328) rfl) decl ih
  obtain ⟨v, vRead, vLen, _, bounded⟩ := boundedResult h store literals reads (out := 99)
    (by decide) (by decide) (by decide)
  have zero : x.digits.length = 0 :=
    ops.lenA.trans (congrArg Fin.val (h.poly (e := c 14) (by decide) : cell r.cur 14 = 0))
  have result : v.digits.length = 0 :=
    vLen.trans (congrArg Fin.val (h.poly (e := c 101) (by decide) : cell r.cur 101 = 0))
  exact ops.red vRead fun cl => .red_nat_shift_left_zero _ _ _ _ _ _ _ x y v bounded ops.address
    ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips zero result cl

include store literals ranks levels routing reads in
/-- A logic row: the operator of the class of its address applied to both
arguments, the bounded result and the NatLogic fact at the largest of the
three counts. -/
theorem logical_row {sel pin mult cls : Nat} {kind : F}
    (h : Active params events (logical sel pin mult kind) r)
    (operator : NatOp.pinSlots[cls]? = some pin)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    ∃ (x y v : Literal) (left right : ReadFlags) (t : VLean.Expr) (p : Nat),
      Operands Γ d traces r (plainHeader sel pin) (cls + 1) x y left right t p ∧
      readExpr d traces (cell r.cur 99) = v.expr ∧ natBounded (decode v.digits) ∧
      NatLogic x.digits y.digits v.digits kind.val
        (max (max x.digits.length y.digits.length) v.digits.length) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := plainHeader sel pin) h store literals
    ranks levels routing (reads.operator operator) decl ih
  have inZ : ∀ e ∈ eq sel 100 (k 9) :: (Largest.mk 14 23 101 172).zeros sel,
      e ∈ (logical sel pin mult kind).zeros := fun _ mem => List.mem_append_right _ mem
  have inR : ∀ it ∈ [need sel 102 [c 99],
      need sel 98 [c 12, c 21, c 99, k kind, (Largest.mk 14 23 101 172).value]],
      it ∈ (logical sel pin mult kind).reads := fun _ mem => List.mem_append_right _ mem
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 99)
    (List.mem_append_left _ (by simp [logical, plainHeader, differenceHeader, Binary.reads]))
    (inZ _ (by simp [logical, plainHeader, differenceHeader]))
    (inR _ (by simp [logical, plainHeader, differenceHeader]))
  have result := logic h reads (ia := 12) (ib := 21) (iv := 99) (kind := kind)
    (g := ⟨14, 23, 101, 172⟩) ops.litA ops.lenA ops.boundA ops.litB ops.lenB ops.boundB vRead vLen
    vBound (fun e mem => inZ e (List.mem_cons_of_mem _ mem))
    (fun _ mem => List.mem_append_right _ mem)
    (inR _ (by simp [logical, plainHeader, differenceHeader]))
  exact ⟨x, y, v, left, right, t, p, ops, vRead, bounded, result⟩

include store literals ranks levels routing reads in
/-- `red-nat-land`: `Nat.land a b` reduces to the bounded literal of the
limbwise conjunction. -/
theorem land_row (h : Active params events land r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, v, left, right, t, p, ops, vRead, bounded, result⟩ :=
    logical_row store literals ranks levels routing reads (cls := 9) h rfl decl ih
  exact ops.red vRead fun cl => .red_nat_land _ _ _ _ _ _ _ x y v bounded ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips result cl

include store literals ranks levels routing reads in
/-- `red-nat-lor`: `Nat.lor a b` reduces to the bounded literal of the
limbwise disjunction. -/
theorem lor_row (h : Active params events lor r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, v, left, right, t, p, ops, vRead, bounded, result⟩ :=
    logical_row store literals ranks levels routing reads (cls := 10) h rfl decl ih
  exact ops.red vRead fun cl => .red_nat_lor _ _ _ _ _ _ _ x y v bounded ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips result cl

include store literals ranks levels routing reads in
/-- `red-nat-xor`: `Nat.xor a b` reduces to the bounded literal of the
limbwise exclusive disjunction. -/
theorem xor_row (h : Active params events xor r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 135).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 135).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 90)) (readExpr d traces (cell r.cur 99)) := by
  obtain ⟨x, y, v, left, right, t, p, ops, vRead, bounded, result⟩ :=
    logical_row store literals ranks levels routing reads (cls := 11) h rfl decl ih
  exact ops.red vRead fun cl => .red_nat_xor _ _ _ _ _ _ _ x y v bounded ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips result cl

include store literals ranks levels reads in
/-- The Red cases of AIR 222. Every reduction that a row reads comes from
the judgments below the rank of its conclusion. -/
theorem red_difference_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 222)
    (implicit : ImplicitPins params d Γ.1 events (Used route))
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have mem : route ∈ routes.filter (fun t => t.air == 222) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  change route ∈ [_, _, _, _, _, _, _, _, _, _, _, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h, values⟩ := active_of_provider (m := sub) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact sub_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := subTrunc) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact subTrunc_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := beqTrue) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact beqTrue_row store literals ranks levels routing reads h
      (implicit.boolTrue ⟨beqTrueSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := beqLess) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact beqLess_row store literals ranks levels routing reads h
      (implicit.boolFalse ⟨beqLessSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := shiftLeft) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact shiftLeft_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := shiftRight) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact shiftRight_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := shiftLeftZero) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact shiftLeftZero_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := shiftRightZero) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact shiftRightZero_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := land) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact land_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := lor) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact lor_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := xor) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact xor_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := beqGreater) inventory
      (by simp [members, difference]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact beqGreater_row store literals ranks levels routing reads h
      (implicit.boolFalse ⟨beqGreaterSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih

end VLean.K.Judgment.Arithmetic
