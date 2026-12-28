import Proof.K.Judgment.Arithmetic.Power

/-! The Red cases of AIR 223 (`group-natural-product`) that end in
NatProduct and NatAdd requests or in empty literals: `red-nat-mul`,
`red-nat-gcd-left`, `red-nat-gcd-right`, `red-nat-div`, `red-nat-mod`,
`red-nat-div-zero` and `red-nat-mod-zero`. The cases of
`Rule::power_reduction` are in `Power`. -/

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
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The division certificate of `red-nat-div` and `red-nat-mod` for the
literals of both operands. The quotient is a literal because the
NatProduct request reads it. -/
theorem quotient (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true) (reads : RowReads params d Γ.1 traces events)
    {x y : Literal} (readX : readExpr d traces (cell r.cur 18) = x.expr)
    (lenX : x.digits.length = (cell r.cur 20).val) (boundX : (cell r.cur 20).val < 2 ^ 28)
    (readY : readExpr d traces (cell r.cur 27) = y.expr)
    (lenY : y.digits.length = (cell r.cur 29).val) (boundY : (cell r.cur 29).val < 2 ^ 28)
    (zs : ∀ e ∈ divisionZeros m.selector, e ∈ m.zeros)
    (rs : ∀ it ∈ divisionReads m.selector, it ∈ m.reads)
    (ss : ∀ s ∈ divisionSplits m.selector, s ∈ m.splits) :
    ∃ q rem product gap : Literal, readExpr d traces (cell r.cur 150) = q.expr ∧
      readExpr d traces (cell r.cur 159) = rem.expr ∧ 0 < gap.digits.length ∧
      NatProduct y.digits q.digits product.digits ∧ Primitive.Sum product rem x ∧
      Primitive.Sum rem gap y := by
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ := literal h store literals (start := 123)
    (rs _ (by simp [divisionReads])) (zs _ (by simp [divisionZeros]))
  obtain ⟨multiple, multipleRead, multipleLen, multipleBound⟩ :=
    literal h store literals (start := 141) (rs _ (by simp [divisionReads]))
      (zs _ (by simp [divisionZeros]))
  obtain ⟨rem, remRead, remLen, remBound⟩ := literal h store literals (start := 159)
    (rs _ (by simp [divisionReads])) (zs _ (by simp [divisionZeros]))
  obtain ⟨b, q, w, readB, qRead, readW, times⟩ :=
    product h reads (ia := 27) (ib := 150) (iv := 141) (rs _ (by simp [divisionReads]))
  rw [literal_eq (readB.symm.trans readY), literal_eq (readW.symm.trans multipleRead)] at times
  have positive : 0 < gap.digits.length :=
    gapLen ▸ nonzero h (col := 125) (low := 214) (ss _ (by simp [divisionSplits]))
  have dividend := sum h reads (ia := 141) (ib := 159) (iv := 18) (g := ⟨143, 161, 20, 216⟩)
    multipleRead multipleLen multipleBound remRead remLen remBound readX lenX boundX
    (fun e mem => zs e (List.mem_append_left _ (List.mem_append_right _ mem)))
    (fun s mem => ss s (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
    (rs _ (by simp [divisionReads]))
  have divisor := sum h reads (ia := 159) (ib := 123) (iv := 27) (g := ⟨161, 125, 29, 224⟩)
    remRead remLen remBound gapRead gapLen gapBound readY lenY boundY
    (fun e mem => zs e (List.mem_append_right _ mem))
    (fun s mem => ss s (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
    (rs _ (by simp [divisionReads]))
  exact ⟨q, rem, multiple, gap, qRead, remRead, positive, times, dividend, divisor⟩

/-- The four NatProduct requests of a gcd row for the literals of both
operands, the result and the two multiples. The cofactors and the two
coefficients are literals because the requests read them. -/
theorem cofactors (h : Active params events m r) (reads : RowReads params d Γ.1 traces events)
    {x y v ua vb : Literal} (readX : readExpr d traces (cell r.cur 18) = x.expr)
    (readY : readExpr d traces (cell r.cur 27) = y.expr)
    (readV : readExpr d traces (cell r.cur 105) = v.expr)
    (readUa : readExpr d traces (cell r.cur 150) = ua.expr)
    (readVb : readExpr d traces (cell r.cur 168) = vb.expr)
    (rs : ∀ it ∈ gcdProducts m.selector, it ∈ m.reads) :
    ∃ fx fy u w : Literal, NatProduct v.digits fx.digits x.digits ∧
      NatProduct v.digits fy.digits y.digits ∧ NatProduct u.digits x.digits ua.digits ∧
      NatProduct w.digits y.digits vb.digits := by
  obtain ⟨o, fx, a, readO, _, readA, factorX⟩ :=
    product h reads (ia := 105) (ib := 177) (iv := 18) (rs _ (by simp [gcdProducts]))
  rw [literal_eq (readO.symm.trans readV), literal_eq (readA.symm.trans readX)] at factorX
  obtain ⟨o, fy, b, readO, _, readB, factorY⟩ :=
    product h reads (ia := 105) (ib := 186) (iv := 27) (rs _ (by simp [gcdProducts]))
  rw [literal_eq (readO.symm.trans readV), literal_eq (readB.symm.trans readY)] at factorY
  obtain ⟨u, a, s, _, readA, readS, leftMultiple⟩ :=
    product h reads (ia := 141) (ib := 18) (iv := 150) (rs _ (by simp [gcdProducts]))
  rw [literal_eq (readA.symm.trans readX), literal_eq (readS.symm.trans readUa)] at leftMultiple
  obtain ⟨w, b, s, _, readB, readS, rightMultiple⟩ :=
    product h reads (ia := 159) (ib := 27) (iv := 168) (rs _ (by simp [gcdProducts]))
  rw [literal_eq (readB.symm.trans readY), literal_eq (readS.symm.trans readVb)] at rightMultiple
  exact ⟨fx, fy, u, w, factorX, factorY, leftMultiple, rightMultiple⟩

variable (store : Store key params pvs heights traces events d)
  (literals : Literals.checkInventory key = true)
  (ranks : Constants.checkDeclarationRanks key = true)
  (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
  (routing : Routing key params pvs traces events)
  (reads : RowReads params d Γ.1 traces events)

include store literals ranks levels routing reads in
/-- `red-nat-mul`: `Nat.mul a b` reduces to the bounded literal that the
NatProduct request gives for the literals of `a` and `b`. -/
theorem mul_row (h : Active params events mul r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 141).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 141).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := shortHeader 6 1072) h store literals
    ranks levels routing (reads.operator (cls := 2) (start := 1072) rfl) decl ih
  obtain ⟨a, b, v, readA, readB, vRead, times⟩ :=
    product h reads (ia := 18) (ib := 27) (iv := 105) (by decide)
  rw [literal_eq (readA.symm.trans ops.litA), literal_eq (readB.symm.trans ops.litB)] at times
  have bounded : natBounded (decode v.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 105]) (by decide)) vRead
  exact ops.red vRead fun cl => .red_nat_mul _ _ _ _ _ _ _ x y v bounded ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips times cl

include store literals ranks levels routing reads in
/-- `red-nat-gcd-left`: `Nat.gcd a b` reduces to a bounded common divisor
of both literals that is a difference of their multiples. -/
theorem gcdLeft_row (h : Active params events gcdLeft r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 195).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 195).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := gcdHeader 12) h store literals ranks
    levels routing (reads.operator (cls := 5) (start := 1168) rfl) decl ih
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 105)
    (by decide) (by decide) (by decide)
  obtain ⟨ua, uaRead, uaLen, uaBound⟩ :=
    literal h store literals (start := 150) (by decide) (by decide)
  obtain ⟨vb, vbRead, vbLen, vbBound⟩ :=
    literal h store literals (start := 168) (by decide) (by decide)
  obtain ⟨fx, fy, u, w, factorX, factorY, leftMultiple, rightMultiple⟩ :=
    cofactors h reads ops.litA ops.litB vRead uaRead vbRead (by decide)
  have difference := sum h reads (ia := 168) (ib := 105) (iv := 150) (g := ⟨170, 107, 152, 232⟩)
    vbRead vbLen vbBound vRead vLen vBound uaRead uaLen uaBound
    (by decide) (by decide) (by decide)
  exact ops.red vRead fun cl => .red_nat_gcd_left _ _ _ _ _ _ _ x y v fx fy u w ua vb bounded
    ops.address ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips
    factorX factorY leftMultiple rightMultiple difference cl

include store literals ranks levels routing reads in
/-- `red-nat-gcd-right`: as `red-nat-gcd-left`, with the multiples in the
other order. -/
theorem gcdRight_row (h : Active params events gcdRight r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 195).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 195).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := gcdHeader 13) h store literals ranks
    levels routing (reads.operator (cls := 5) (start := 1168) rfl) decl ih
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 105)
    (by decide) (by decide) (by decide)
  obtain ⟨ua, uaRead, uaLen, uaBound⟩ :=
    literal h store literals (start := 150) (by decide) (by decide)
  obtain ⟨vb, vbRead, vbLen, vbBound⟩ :=
    literal h store literals (start := 168) (by decide) (by decide)
  obtain ⟨fx, fy, u, w, factorX, factorY, leftMultiple, rightMultiple⟩ :=
    cofactors h reads ops.litA ops.litB vRead uaRead vbRead (by decide)
  have difference := sum h reads (ia := 150) (ib := 105) (iv := 168) (g := ⟨152, 107, 170, 232⟩)
    uaRead uaLen uaBound vRead vLen vBound vbRead vbLen vbBound
    (by decide) (by decide) (by decide)
  exact ops.red vRead fun cl => .red_nat_gcd_right _ _ _ _ _ _ _ x y v fx fy u w ua vb bounded
    ops.address ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips
    factorX factorY leftMultiple rightMultiple difference cl

include store literals ranks levels routing reads in
/-- `red-nat-div`: `Nat.div a b` reduces to the bounded quotient of the
division certificate. -/
theorem div_row (h : Active params events div r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 177).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 177).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := divisionHeader 14 1104) h store literals
    ranks levels routing (reads.operator (cls := 3) (start := 1104) rfl) decl ih
  obtain ⟨q, rem, multiple, gap, qRead, _, positive, times, dividend, divisor⟩ :=
    quotient h store literals reads ops.litA ops.lenA ops.boundA ops.litB ops.lenB ops.boundB
      (by decide) (by decide) (by decide)
  have same : cell r.cur 105 = cell r.cur 150 := h.column (rhs := c 150) (by decide)
  have vRead : readExpr d traces (cell r.cur 105) = q.expr :=
    (congrArg (readExpr d traces) same).trans qRead
  have bounded : natBounded (decode q.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 105]) (by decide)) vRead
  exact ops.red vRead fun cl => .red_nat_div _ _ _ _ _ _ _ x y q q rem multiple gap bounded
    ops.address ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips
    positive times dividend divisor rfl cl

include store literals ranks levels routing reads in
/-- `red-nat-mod`: `Nat.mod a b` reduces to the bounded remainder of the
division certificate. -/
theorem mod_row (h : Active params events mod r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 177).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 177).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := divisionHeader 15 1136) h store literals
    ranks levels routing (reads.operator (cls := 4) (start := 1136) rfl) decl ih
  obtain ⟨q, rem, multiple, gap, _, remRead, positive, times, dividend, divisor⟩ :=
    quotient h store literals reads ops.litA ops.lenA ops.boundA ops.litB ops.lenB ops.boundB
      (by decide) (by decide) (by decide)
  have same : cell r.cur 105 = cell r.cur 159 := h.column (rhs := c 159) (by decide)
  have vRead : readExpr d traces (cell r.cur 105) = rem.expr :=
    (congrArg (readExpr d traces) same).trans remRead
  have bounded : natBounded (decode rem.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 105]) (by decide)) vRead
  exact ops.red vRead fun cl => .red_nat_mod _ _ _ _ _ _ _ x y rem q rem multiple gap bounded
    ops.address ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips
    positive times dividend divisor rfl cl

include store literals ranks levels routing reads in
/-- `red-nat-div-zero`: `Nat.div a b` reduces to the literal without limbs
when the literal of `b` has none. -/
theorem divZero_row (h : Active params events divZero r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 141).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 141).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := shortHeader 16 1104) h store literals
    ranks levels routing (reads.operator (cls := 3) (start := 1104) rfl) decl ih
  obtain ⟨v, vRead, vLen, _, bounded⟩ := boundedResult h store literals reads (out := 105)
    (by decide) (by decide) (by decide)
  have zero : y.digits.length = 0 :=
    ops.lenB.trans (congrArg Fin.val (h.poly (e := c 29) (by decide) : cell r.cur 29 = 0))
  have result : v.digits.length = 0 :=
    vLen.trans (congrArg Fin.val (h.poly (e := c 107) (by decide) : cell r.cur 107 = 0))
  exact ops.red vRead fun cl => .red_nat_div_zero _ _ _ _ _ _ _ x y v bounded ops.address ops.decl
    left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips zero result cl

include store literals ranks levels routing reads in
/-- `red-nat-mod-zero`: `Nat.mod a b` reduces to the bounded literal of `a`
when the literal of `b` has no limbs. -/
theorem modZero_row (h : Active params events modZero r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 141).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 141).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := shortHeader 17 1136) h store literals
    ranks levels routing (reads.operator (cls := 4) (start := 1136) rfl) decl ih
  have same : cell r.cur 105 = cell r.cur 18 := h.column (rhs := c 18) (by decide)
  have vRead : readExpr d traces (cell r.cur 105) = x.expr :=
    (congrArg (readExpr d traces) same).trans ops.litA
  have bounded : natBounded (decode x.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 105]) (by decide)) vRead
  have zero : y.digits.length = 0 :=
    ops.lenB.trans (congrArg Fin.val (h.poly (e := c 29) (by decide) : cell r.cur 29 = 0))
  exact ops.red vRead fun cl => .red_nat_mod_zero _ _ _ _ _ _ _ x y x bounded ops.address ops.decl
    left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips zero rfl cl

include store literals ranks levels reads in
/-- The Red cases of AIR 223. Every reduction that a row reads comes from
the judgments below the rank of its conclusion. -/
theorem red_product_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 223)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have mem : route ∈ routes.filter (fun t => t.air == 223) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  change route ∈ [_, _, _, _, _, _, _, _, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h, values⟩ := active_of_provider (m := mul) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact mul_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := pow) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact pow_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := powBase) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact powBase_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := gcdLeft) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact gcdLeft_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := gcdRight) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact gcdRight_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := div) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact div_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := mod) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact mod_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := divZero) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact divZero_row store literals ranks levels routing reads h decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := modZero) inventory
      (by simp [members, multiplication]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact modZero_row store literals ranks levels routing reads h decl ih

end VLean.K.Judgment.Arithmetic
