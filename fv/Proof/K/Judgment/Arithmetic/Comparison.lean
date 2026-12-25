import Proof.K.Judgment.Arithmetic.Implicit

/-! The five Red cases of AIR 221 (`group-natural-comparison`):
`red-nat-ble-true`, `red-nat-ble-false`, `red-nat-zero`, `red-nat-succ`
and `red-nat-succ-lit`. -/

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
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

variable (store : Store key params pvs heights traces events d)
  (literals : Literals.checkInventory key = true)
  (ranks : Constants.checkDeclarationRanks key = true)
  (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
  (routing : Routing key params pvs traces events)
  (reads : RowReads params d Γ.1 traces events)

include store literals ranks levels in
/-- `red-nat-zero`: the literal without limbs reduces to `Nat.zero`. -/
theorem zero_row (h : Active params events zero r)
    (zeroPin : ReadsPin params d events Γ.1 560 fun slot => Γ.1.natCtorAddress slot = some false)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 56).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 56).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 29)) (readExpr d traces (cell r.cur 38)) := by
  obtain ⟨x, subject, length, _⟩ := literal h store literals (start := 29) (by decide) (by decide)
  have empty : x.digits.length = 0 := by
    rw [length, show cell r.cur (29 + 2) = 0 from h.poly (e := c 31) (by decide)]
    rfl
  have result : readExpr d traces (cell r.cur 38) = .const (d.slot (cell r.cur 5)) [] :=
    constant h store levels (p := zeroHead) (by decide) (by decide)
  have declared : Γ.1.constType (d.slot (cell r.cur 5)) 0 (readExpr d traces (cell r.cur 47))
      (cell r.cur 76).val :=
    pinnedDeclared h store.batch ranks (p := zeroHead) (parent := 56)
      (by decide) (by decide) (by decide) decl ih
  have role := zeroPin.read (address h (slot := 5) (pin := 560) (by decide)) declared
  have cl := closed h store (left := 29) (right := 38) (by decide) (by decide) (by decide)
    (by decide)
  rw [subject, result] at cl ⊢
  exact Recursive.baseFull (.red_nat_zero x _ _ _ empty role declared cl)

include store literals ranks levels reads in
/-- `red-nat-succ`: a bounded literal reduces to the successor of its
predecessor literal. -/
theorem succ_row (h : Active params events succ r)
    (succPin : ReadsPin params d events Γ.1 592 fun slot => Γ.1.natCtorAddress slot = some true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 83).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 83).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 29)) (readExpr d traces (cell r.cur 38)) := by
  obtain ⟨x, subject, xLen, xBound⟩ :=
    literal h store literals (start := 29) (by decide) (by decide)
  obtain ⟨pred, predRead, predLen, predBound⟩ :=
    literal h store literals (start := 65) (by decide) (by decide)
  obtain ⟨one, oneRead, oneLen, _⟩ :=
    literal h store literals (start := 56) (by decide) (by decide)
  simp only [Nat.reduceAdd] at xLen xBound predLen predBound oneLen
  have unitLength : one.digits.length = 1 := by
    rw [oneLen, show cell r.cur 58 = 1 from h.column (rhs := k 1) (by decide)]
    rfl
  have unitDigit : digit one.digits 0 = 1 :=
    reads.digit (h.request (bus := 95) (message := [c 56, k 0, k 1]) (by decide)) oneRead
  have length : (cell r.cur 31 + cell r.cur 89).val = max (cell r.cur 67).val (cell r.cur 31).val :=
    pairMaximum h (left := 67) (right := 31) (bit := 88) (by decide) (by decide) predBound xBound
  have nonzero := positive h (p := succPositive) (value := cell r.cur 31 + cell r.cur 89)
    (by decide) (by decide) (by simp only [succPositive, total]; grind)
  have request := h.request (bus := 96) (message := [c 65, c 56, c 29, c 31 +ₑ c 89, k 0])
    (by decide)
  simp only [List.map_cons, List.map_nil, total] at request
  have add := reads.add request predRead oneRead subject
  rw [length, ← predLen, ← xLen] at add nonzero
  have bounded : natBounded (decode x.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 29]) (by decide)) subject
  have app := store.app (h.expr (start := 38) (by decide)).fields
    (h.column (col := 39) (rhs := k 4) (by decide))
  have fn : cell r.cur 40 = cell r.cur 47 := h.column (rhs := c 47) (by decide)
  have arg : cell r.cur 41 = cell r.cur 65 := h.column (rhs := c 65) (by decide)
  have head : readExpr d traces (cell r.cur 47) = .const (d.slot (cell r.cur 5)) [] :=
    constant h store levels (p := succHead) (by decide) (by decide)
  have declared : Γ.1.constType (d.slot (cell r.cur 5)) 0 (readExpr d traces (cell r.cur 74))
      (cell r.cur 113).val :=
    pinnedDeclared h store.batch ranks (p := succHead) (parent := 83)
      (by decide) (by decide) (by decide) decl ih
  have role := succPin.read (address h (slot := 5) (pin := 592) (by decide)) declared
  have cl := closed h store (left := 29) (right := 38) (by decide) (by decide) (by decide)
    (by decide)
  rw [app, fn, arg, subject, head, predRead] at cl ⊢
  exact Recursive.baseFull (.red_nat_succ x pred one _ _ _ bounded unitLength unitDigit nonzero
    add role declared cl)

include store literals ranks levels routing reads in
/-- `red-nat-succ-lit`: the successor of an argument that reduces to the
reduct of a literal is the bounded successor literal. -/
theorem succLit_row (h : Active params events succLit r)
    (zeroPin : ReadsPin params d events Γ.1 560 fun slot => Γ.1.natCtorAddress slot = some false)
    (succPin : ReadsPin params d events Γ.1 592 fun slot => Γ.1.natCtorAddress slot = some true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 125).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 125).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 47)) (readExpr d traces (cell r.cur 56)) := by
  obtain ⟨x, result, xLen, xBound⟩ :=
    literal h store literals (start := 56) (by decide) (by decide)
  obtain ⟨pred, predRead, predLen, predBound⟩ :=
    literal h store literals (start := 107) (by decide) (by decide)
  obtain ⟨one, oneRead, oneLen, _⟩ :=
    literal h store literals (start := 98) (by decide) (by decide)
  simp only [Nat.reduceAdd] at xLen xBound predLen predBound oneLen
  have unitLength : one.digits.length = 1 := by
    rw [oneLen, show cell r.cur 100 = 1 from h.column (rhs := k 1) (by decide)]
    rfl
  have unitDigit : digit one.digits 0 = 1 :=
    reads.digit (h.request (bus := 95) (message := [c 98, k 0, k 1]) (by decide)) oneRead
  have length : (cell r.cur 58 + cell r.cur 143).val =
      max (cell r.cur 109).val (cell r.cur 58).val :=
    pairMaximum h (left := 109) (right := 58) (bit := 142) (by decide) (by decide) predBound
      xBound
  have nonzero := positive h (p := succLitPositive) (value := cell r.cur 58 + cell r.cur 143)
    (by decide) (by decide) (by simp only [succLitPositive, total]; grind)
  have request := h.request (bus := 96) (message := [c 107, c 98, c 56, c 58 +ₑ c 143, k 0])
    (by decide)
  simp only [List.map_cons, List.map_nil, total] at request
  have add := reads.add request predRead oneRead result
  rw [length, ← predLen, ← xLen] at add nonzero
  have bounded : natBounded (decode x.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 56]) (by decide)) result
  have argument := Stuck.optionalRed h routing (site := succLitArgument) (parent := 125)
    (by decide) (by decide) (by decide) (by decide) ih
  have fromLiteral := Stuck.optionalRed h routing (site := succLitLiteral) (parent := 125)
    (by decide) (by decide) (by decide) (by decide) ih
  change Reduces Γ (readExpr d traces (cell r.cur 5)) (readExpr d traces (cell r.cur 14))
    at argument
  change Reduces Γ (readExpr d traces (cell r.cur 107)) (readExpr d traces (cell r.cur 14))
    at fromLiteral
  rw [predRead] at fromLiteral
  have app := store.app (h.expr (start := 47) (by decide)).fields
    (h.column (col := 48) (rhs := k 4) (by decide))
  have fn : cell r.cur 49 = cell r.cur 65 := h.column (rhs := c 65) (by decide)
  have arg : cell r.cur 50 = cell r.cur 5 := h.column (rhs := c 5) (by decide)
  have head : readExpr d traces (cell r.cur 65) = .const (d.slot (cell r.cur 23)) [] :=
    constant h store levels (p := succLitHead) (by decide) (by decide)
  have headDeclared : Γ.1.constType (d.slot (cell r.cur 23)) 0
      (readExpr d traces (cell r.cur 116)) (cell r.cur 157).val :=
    pinnedDeclared h store.batch ranks (p := succLitHead) (parent := 125)
      (by decide) (by decide) (by decide) decl ih
  have role := succPin.read (address h (slot := 23) (pin := 592) (by decide))
    headDeclared
  have zeroDeclared := declared h store.batch ranks (slot := 74) (ty := 77) (rank := 170)
    (parent := 125) (by decide) (by decide) (by decide) (by decide) decl ih
  have support : NatCtorSlot Γ.1 false :=
    ⟨_, _, _, zeroPin.read (address h (slot := 74) (pin := 560) (by decide))
      zeroDeclared, zeroDeclared⟩
  have cl := closed h store (left := 47) (right := 56) (by decide) (by decide) (by decide)
    (by decide)
  rw [app, fn, arg, result, head] at cl ⊢
  rcases argument with sameA | redA <;> rcases fromLiteral with sameL | redL
  · exact Recursive.baseFull (.red_nat_succ_lit x pred one _ _ _ _ _ bounded
      false (fun bad => nomatch bad) (fun _ => sameA) false (fun bad => nomatch bad)
      (fun _ => sameL) unitLength unitDigit nonzero add role headDeclared support cl)
  · exact Recursive.baseFull (.red_nat_succ_lit x pred one _ _ _ _ _ bounded
      false (fun bad => nomatch bad) (fun _ => sameA) true (fun _ => redL)
      (fun bad => nomatch bad) unitLength unitDigit nonzero add role headDeclared support cl)
  · exact Recursive.baseFull (.red_nat_succ_lit x pred one _ _ _ _ _ bounded
      true (fun _ => redA) (fun bad => nomatch bad) false (fun bad => nomatch bad)
      (fun _ => sameL) unitLength unitDigit nonzero add role headDeclared support cl)
  · exact Recursive.baseFull (.red_nat_succ_lit x pred one _ _ _ _ _ bounded
      true (fun _ => redA) (fun bad => nomatch bad) true (fun _ => redL)
      (fun bad => nomatch bad) unitLength unitDigit nonzero add role headDeclared support cl)

include store literals ranks levels routing reads in
/-- `red-nat-ble-true`: `Nat.ble a b` reduces to `Bool.true` when the
literal of `a` plus a gap is the literal of `b`. -/
theorem bleTrue_row (h : Active params events bleTrue r)
    (truePin : ReadsPin params d events Γ.1 624 fun slot => Γ.1.boolCtorAddress slot = some true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 170).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 170).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 83)) (readExpr d traces (cell r.cur 92)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := bleHeader 0) h store literals ranks
    levels routing (reads.operator (cls := 8) (start := 976) rfl) decl ih
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ :=
    literal h store literals (start := 110) (by decide) (by decide)
  have result : readExpr d traces (cell r.cur 92) = .const (d.slot (cell r.cur 128)) [] :=
    constant h store levels (p := bleResult 624) (by decide) (by decide)
  have resultDecl : Γ.1.constType (d.slot (cell r.cur 128)) 0
      (readExpr d traces (cell r.cur 152)) (cell r.cur 222).val :=
    pinnedDeclared h store.batch ranks (p := bleResult 624) (parent := 170)
      (by decide) (by decide) (by decide) decl ih
  have boolAddress := truePin.read
    (address h (slot := 128) (pin := 624) (by decide)) resultDecl
  have total := sum h reads (ia := 5) (ib := 110) (iv := 14) (g := ⟨7, 112, 16, 225⟩)
    ops.litA ops.lenA ops.boundA gapRead gapLen gapBound ops.litB ops.lenB ops.boundB
    (by decide) (by decide) (by decide)
  exact ops.red result fun cl => .red_nat_ble_true _ _ _ _ _ _ _ x y ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ _ boolAddress resultDecl
    gap total cl

include store literals ranks levels routing reads in
/-- `red-nat-ble-false`: `Nat.ble a b` reduces to `Bool.false` when the
literal of `b` plus a nonzero gap is the literal of `a`. -/
theorem bleFalse_row (h : Active params events bleFalse r)
    (falsePin : ReadsPin params d events Γ.1 656 fun slot => Γ.1.boolCtorAddress slot = some false)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 170).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 170).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 83)) (readExpr d traces (cell r.cur 92)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ := operands (b := bleHeader 1) h store literals ranks
    levels routing (reads.operator (cls := 8) (start := 976) rfl) decl ih
  obtain ⟨gap, gapRead, gapLen, gapBound⟩ :=
    literal h store literals (start := 110) (by decide) (by decide)
  have result : readExpr d traces (cell r.cur 92) = .const (d.slot (cell r.cur 128)) [] :=
    constant h store levels (p := bleResult 656) (by decide) (by decide)
  have resultDecl : Γ.1.constType (d.slot (cell r.cur 128)) 0
      (readExpr d traces (cell r.cur 152)) (cell r.cur 222).val :=
    pinnedDeclared h store.batch ranks (p := bleResult 656) (parent := 170)
      (by decide) (by decide) (by decide) decl ih
  have boolAddress := falsePin.read
    (address h (slot := 128) (pin := 656) (by decide)) resultDecl
  have positive : 0 < gap.digits.length := gapLen ▸ nonzero h (col := 112) (low := 225) (by decide)
  have total := sum h reads (ia := 14) (ib := 110) (iv := 5) (g := ⟨16, 112, 7, 227⟩)
    ops.litB ops.lenB ops.boundB gapRead gapLen gapBound ops.litA ops.lenA ops.boundA
    (by decide) (by decide) (by decide)
  exact ops.red result fun cl => .red_nat_ble_false _ _ _ _ _ _ _ x y ops.address ops.decl left
    right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ _ boolAddress resultDecl
    gap positive total cl

include store literals ranks levels reads in
/-- The Red cases of AIR 221. Every reduction that a row reads comes from
the judgments below the rank of its conclusion. -/
theorem red_comparison_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 221)
    (implicit : ImplicitPins params d Γ.1 events (Used route))
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have mem : route ∈ routes.filter (fun t => t.air == 221) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  change route ∈ [_, _, _, _, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h, values⟩ := active_of_provider (m := bleTrue) inventory
      (by simp [members, comparison]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact bleTrue_row store literals ranks levels routing reads h
      (implicit.boolTrue ⟨bleTrueSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := bleFalse) inventory
      (by simp [members, comparison]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact bleFalse_row store literals ranks levels routing reads h
      (implicit.boolFalse ⟨bleFalseSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := zero) inventory
      (by simp [members, comparison]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact zero_row store literals ranks levels h
      (implicit.zero ⟨zeroSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := succ) inventory
      (by simp [members, comparison]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact succ_row store literals ranks levels reads h
      (implicit.succ ⟨succSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩) decl ih
  · obtain ⟨h, values⟩ := active_of_provider (m := succLit) inventory
      (by simp [members, comparison]) routing provider rfl rfl rfl
    obtain ⟨rfl, rfl, rfl⟩ := message_eq values
    exact succLit_row store literals ranks levels routing reads h
      (implicit.zero ⟨succLitSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inl rfl⟩)
      (implicit.succ ⟨succLitSite, by simp [sites], ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩) decl ih

end VLean.K.Judgment.Arithmetic
