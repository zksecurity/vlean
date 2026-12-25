import Proof.K.Judgment.Arithmetic.Inventory
import Proof.K.Judgment.Stuck.Premises
import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.Literals.Store

/-! The selected row of an arithmetic Red provider, and what its literal,
constant and comparison columns state. -/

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

/-- The row of a matched member that supplies a Red provider event is
selected, satisfies the member's polynomials, sends its requests and has
its range checks. The provider message is the member's message. -/
theorem active_of_matched {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {message : List F}
    (matched : m.matches a = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 message)
    (gate : route.gate = .grouped m.selector)
    (msg : route.message = m.message) :
    Active params events m (frameAt trace pv j) ∧
      m.message.map (total params (frameAt trace pv j)) = message := by
  have live := provider.live
  rw [gate] at live
  obtain ⟨_, _, _, received⟩ := provider.received
  have values := congrArg (fun e : Event => e.1.2) received
  simp only [emit, Route.provider, msg] at values
  exact ⟨⟨live, fun mem => (row_total provider.accepted).1 _ (m.zero_mem matched mem),
    fun mem => provider.included _ (L.row_emit provider.accepted (m.read_mem matched mem)),
    fun mem on => (Range.split_of_row routing.range provider.accepted provider.included
      (m.split_mem matched mem) on).2⟩, values⟩

/-- `active_of_matched` for a member of the inventory. -/
theorem active_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {message : List F}
    (inventory : checkInventory key = true) (listed : m ∈ members)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 message)
    (air : route.air = m.air) (gate : route.gate = .grouped m.selector)
    (msg : route.message = m.message) :
    Active params events m (frameAt trace pv j) ∧
      m.message.map (total params (frameAt trace pv j)) = message :=
  active_of_matched (matches_at inventory listed (air ▸ provider.airAt)) routing provider gate msg

/-- The limb count of a NAT record is a 28-bit natural. -/
theorem count_lt (batch : Batch key params pvs heights traces events)
    (literals : Literals.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true) {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 9) :
    x.val < 2 ^ 28 := by
  obtain ⟨arity, trace, j, found⟩ := batch.lookupExpr sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨ht, hx, _⟩ := eq
  have tag9 : cell (frameAt trace #[] j).cur 9 = 9 := ht.symm.trans kind
  have shape := batch.checkedRow expressions found
  rw [hx]
  fin_cases arity
  · have z := shape.kind0
    rw [tag9] at z
    exact absurd z (by decide)
  · exact Literals.count_bound batch literals expressions found (.inl tag9)
  · have z := shape.kind2
    rw [tag9] at z
    exact absurd z (by decide)
  · have z := shape.kind3
    rw [tag9] at z
    exact absurd z (by decide)

/-- A NAT record reads as a canonical literal whose number of limbs is the
count field of the record. -/
theorem literal (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true) {start : Nat}
    (sent : record m.selector 3 start 9 ∈ m.reads)
    (kind : eq m.selector (start + 1) (k 9) ∈ m.zeros) :
    ∃ x : Literal, readExpr d traces (cell r.cur start) = x.expr ∧
      x.digits.length = (cell r.cur (start + 2)).val ∧ (cell r.cur (start + 2)).val < 2 ^ 28 := by
  have request := (h.expr sent).fields
  have tag : cell r.cur (start + 1) = 9 := h.column (rhs := k 9) kind
  obtain ⟨row, same, rowTag, rowCount, _⟩ := store.read_ctor request
  have natTag : (cell row 9).val = 9 := congrArg Fin.val (rowTag.trans tag)
  refine ⟨(d.readNat (cell r.cur start) (cell row 10)
      (Vector.ofFn fun i => cell row (102 + i.val))).val, ?_, ?_,
    count_lt store.batch literals store.expressions request tag⟩
  · simpa only [construct, natTag] using same
  · rw [← rowCount]
    exact (d.readNat (cell r.cur start) (cell row 10) _).property

/-- A pinned constant without universe arguments. -/
theorem constant (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    {p : Pinned} (zs : ∀ e ∈ p.zeros m.selector, e ∈ m.zeros)
    (rs : ∀ it ∈ p.reads m.selector, it ∈ m.reads) :
    readExpr d traces (cell r.cur p.head) = .const (d.slot (cell r.cur p.slot)) [] := by
  have head := Normal.const_read store
    (h.expr (start := p.head) (rs _ (by simp [Pinned.reads])))
    (h.column (rhs := k 3) (zs _ (by simp [Pinned.zeros])))
  have slot : cell r.cur (p.head + 2) = cell r.cur p.slot :=
    h.column (rhs := c p.slot) (zs _ (by simp [Pinned.zeros]))
  have nil : cell r.cur p.levels = 0 := h.poly (e := c p.levels) (zs _ (by simp [Pinned.zeros]))
  have array : ((6, [cell r.cur (p.head + 3), cell r.cur p.levels, cell r.cur (p.levels + 1),
      cell r.cur (p.levels + 2), cell r.cur (p.levels + 3), cell r.cur (p.levels + 4)]),
      (1 : F)) ∈ events := by
    have sent := h.request (bus := 6) (message := c (p.head + 3) :: (List.range' p.levels 5).map c)
      (rs _ (by simp [Pinned.reads, Pinned.array]))
    simpa only [List.map_cons, List.map_map, Function.comp_def, total, List.range', List.map_nil]
      using sent
  have empty : d.readLevels (cell r.cur (p.head + 3)) = [] := by
    rcases (Arrays.view (b := .level) store.batch store.arrays array).cases with
      ⟨_, none⟩ | ⟨one, _⟩
    · rw [levels, none, List.map_nil]
    · rw [nil] at one
      exact absurd one (by decide)
  rw [head, slot, empty]

/-- The Address request of a pinned constant. -/
theorem address (h : Active params events m r) {slot pin : Nat}
    (sent : need m.selector 28 (c slot :: pinned pin) ∈ m.reads) :
    ((28, cell r.cur slot :: ExportCore.paramDigest params pin), (1 : F)) ∈ events := by
  simpa only [pinned, List.map_cons, List.map_map, Function.comp_def, total,
    ExportCore.paramDigest] using h.request sent

/-- The ConstType fact of a declaration at its own rank, strictly below
the conclusion. The slot record identifies the declaration. -/
theorem declared (h : Active params events m r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) {slot ty rank parent : Nat}
    (record : Normal.record m.selector 7 slot 24 ∈ m.reads)
    (premise : need m.selector 24 [c slot, k 0, c ty, c rank] ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits)
    (split : child (c m.selector) parent rank ∈ m.splits)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur parent).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val) :
    Γ.1.constType (d.slot (cell r.cur slot)) 0 (readExpr d traces (cell r.cur ty))
      (cell r.cur rank).val := by
  have sent : ((24, [cell r.cur slot, 0, cell r.cur ty, cell r.cur rank]), (1 : F)) ∈ events :=
    h.request premise
  obtain ⟨bound, provider⟩ := Constants.declaration_rank batch ranks sent
  have lt := Stuck.smaller h own split h.live bound
  have slotSent : ((7, cell r.cur slot :: L.cols r.cur (slot + 1) 23), (1 : F)) ∈ events :=
    h.record record
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow batch slotSent
  exact decl sent found provider lt ⟨fun lower => ih.check (lower.trans lt),
    fun lower => ih.infer (lower.trans lt), fun lower => ih.red (lower.trans lt),
    fun lower => ih.defeq (lower.trans lt)⟩

/-- The declaration of a pinned constant. -/
theorem pinnedDeclared (h : Active params events m r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) {p : Pinned} {parent : Nat}
    (rs : ∀ it ∈ p.reads m.selector, it ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits) (split : p.split m.selector parent ∈ m.splits)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur parent).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val) :
    Γ.1.constType (d.slot (cell r.cur p.slot)) 0 (readExpr d traces (cell r.cur p.ty))
      (cell r.cur p.rank).val :=
  declared h batch ranks (rs _ (by simp [Pinned.reads])) (rs _ (by simp [Pinned.reads, Pinned.premise]))
    own split decl ih

/-- The role that the address of a pinned constant has in the environment. -/
theorem pinnedRole (h : Active params events m r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) {p : Pinned} {parent : Nat}
    {holds : Nat → Prop}
    (rs : ∀ it ∈ p.reads m.selector, it ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits) (split : p.split m.selector parent ∈ m.splits)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur parent).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val)
    (pin : ReadsPin params d events Γ.1 p.pin holds) : holds (d.slot (cell r.cur p.slot)) :=
  pin.read (address h (rs _ (by simp [Pinned.reads, Pinned.address])))
    (pinnedDeclared h batch ranks rs own split decl ih)

/-- `Spec::maximum`: the right count plus the product column is the larger
of two 28-bit counts. -/
theorem maximum (h : Active params events m r) {mx : Maximum} {left right : F}
    (zs : ∀ e ∈ mx.zeros m.selector, e ∈ m.zeros) (split : mx.split m.selector ∈ m.splits)
    (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (difference : total params r mx.difference = left - right)
    (distance : total params r mx.distance = cell r.cur (mx.bit + 1) * 2 - (left - right)) :
    (right + cell r.cur (mx.bit + 1)).val = max left.val right.val := by
  obtain ⟨b, isBit⟩ := Stuck.bit h (col := mx.bit) (zs _ (by simp [Maximum.zeros]))
  have productZero := h.poly (e := c mx.bit *ₑ mx.difference -ₑ c (mx.bit + 1))
    (zs _ (by simp [Maximum.zeros]))
  simp only [total] at productZero
  rw [difference, isBit] at productZero
  have dist : (total params r mx.distance).val < 2 ^ 28 := h.bound split h.live
  rw [distance] at dist
  cases b
  · have off : cell r.cur (mx.bit + 1) = 0 := by grind
    rw [off] at dist ⊢
    have le := Expressions.le28 (left := left) (right := right) leftBound dist (by grind)
    simp [max_eq_right le]
  · have on : cell r.cur (mx.bit + 1) = left - right := by grind
    rw [on] at dist ⊢
    have le := Expressions.le28 (left := right) (right := left) rightBound dist (by grind)
    have same : right + (left - right) = left := by grind
    rw [same, max_eq_left le]

/-- `Spec::maximum` of two 28-bit counts in their own columns. -/
theorem pairMaximum (h : Active params events m r) {left right bit : Nat}
    (zs : ∀ e ∈ (Maximum.pair left right bit).zeros m.selector, e ∈ m.zeros)
    (split : (Maximum.pair left right bit).split m.selector ∈ m.splits)
    (leftBound : (cell r.cur left).val < 2 ^ 28) (rightBound : (cell r.cur right).val < 2 ^ 28) :
    (cell r.cur right + cell r.cur (bit + 1)).val =
      max (cell r.cur left).val (cell r.cur right).val :=
  maximum h zs split leftBound rightBound
    (by simp only [Maximum.pair]; split <;> simp only [total] <;> grind)
    (by simp only [Maximum.pair]; split <;> simp only [total] <;> grind)

/-- The value of `Largest` is the largest of its three 28-bit counts. -/
theorem largest (h : Active params events m r) {g : Largest}
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (leftBound : (cell r.cur g.left).val < 2 ^ 28) (rightBound : (cell r.cur g.right).val < 2 ^ 28)
    (lastBound : (cell r.cur g.last).val < 2 ^ 28) :
    (total params r g.value).val =
      max (max (cell r.cur g.left).val (cell r.cur g.right).val) (cell r.cur g.last).val := by
  have inputs := pairMaximum h (left := g.left) (right := g.right) (bit := g.bit)
    (fun e mem => zs e (List.mem_append_left _ mem)) (ss _ (by simp [Largest.splits, Largest.first]))
    leftBound rightBound
  have inputBound : (cell r.cur g.right + cell r.cur (g.bit + 1)).val < 2 ^ 28 := by
    rw [inputs]
    exact max_lt leftBound rightBound
  have all := maximum h (mx := g.second) (left := cell r.cur g.right + cell r.cur (g.bit + 1))
    (right := cell r.cur g.last) (fun e mem => zs e (List.mem_append_right _ mem))
    (ss _ (by simp [Largest.splits])) inputBound lastBound
    (by simp only [Largest.second, Maximum.chain]; split <;> simp only [total] <;> grind)
    (by simp only [Largest.second, Maximum.chain]; split <;> simp only [total] <;> grind)
  simp only [Largest.value, total]
  exact all.trans (congrArg (max · _) inputs)

/-- `Rule::lt` of zero and a count: a count whose predecessor is range
checked is positive. -/
theorem nonzero (h : Active params events m r) {col low : Nat}
    (split : positiveCount m.selector col low ∈ m.splits) : 0 < (cell r.cur col).val := by
  have previous : (total params r (k (-1) +ₑ c col)).val < 2 ^ 28 := h.bound split h.live
  by_contra none
  have empty : cell r.cur col = 0 := Fin.ext (by omega)
  simp only [total, empty] at previous
  exact absurd previous (by decide)

/-- `Rule::le` of a 28-bit column and a constant. -/
theorem atMost_le (h : Active params events m r) {col low : Nat} {n : F}
    (split : atMost m.selector col n low ∈ m.splits) (bound : (cell r.cur col).val < 2 ^ 28) :
    (cell r.cur col).val ≤ n.val :=
  Expressions.le28 bound (h.bound split h.live) (by simp only [atMost, total]; grind)

/-- `Spec::less_than` with a zero left operand, forced to hold: a 28-bit
value whose predecessor is range checked is positive. -/
theorem positive (h : Active params events m r) {p : Positive} {value : F}
    (zs : ∀ e ∈ p.zeros m.selector, e ∈ m.zeros) (split : p.split m.selector ∈ m.splits)
    (previous : total params r p.previous = value - 1) : 0 < value.val := by
  have flag : cell r.cur p.bit = 1 := h.column (rhs := k 1) (zs _ (by simp [Positive.zeros]))
  have gate : cell r.cur p.bit = cell r.cur (p.bit + 1) :=
    h.column (rhs := c (p.bit + 1)) (zs _ (by simp [Positive.zeros]))
  have enabled : total params r (c m.selector *ₑ c (p.bit + 1)) = 1 := by
    simp only [total, h.live, ← gate, flag, Fin.one_mul]
  have bound : (total params r p.previous).val < 2 ^ 28 := h.bound split enabled
  rw [previous] at bound
  by_contra none
  have zero : value = 0 := Fin.ext (by omega)
  rw [zero] at bound
  exact absurd bound (by decide)

/-- The closedness of both sides of the conclusion. -/
theorem closed (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {left right : Nat}
    (leftSent : record m.selector 3 left 9 ∈ m.reads)
    (rightSent : record m.selector 3 right 9 ∈ m.reads)
    (leftZero : on m.selector (c (left + 5)) ∈ m.zeros)
    (rightZero : on m.selector (c (right + 5)) ∈ m.zeros) :
    closedPair (readExpr d traces (cell r.cur left)) (readExpr d traces (cell r.cur right)) :=
  ⟨Stuck.closed h store leftSent leftZero, Stuck.closed h store rightSent rightZero⟩

/-- The two flags of an operand from its two optional reductions. -/
theorem flags {a lit w : VLean.Expr} (argument : Reduces Γ a w) (literal : Reduces Γ lit w) :
    ∃ f : ReadFlags, f.steps (Recursive.Red (Recursive.Full Γ.1 Γ.2)) a lit w ∧ f.skips a lit w := by
  rcases argument with sameA | redA <;> rcases literal with sameL | redL
  · exact ⟨⟨false, false⟩, by simp [ReadFlags.steps, ReadFlags.present],
      by simp [ReadFlags.skips, ReadFlags.present, sameA, sameL]⟩
  · exact ⟨⟨false, true⟩, by simpa [ReadFlags.steps, ReadFlags.present] using redL,
      by simpa [ReadFlags.skips, ReadFlags.present] using sameA⟩
  · exact ⟨⟨true, false⟩, by simpa [ReadFlags.steps, ReadFlags.present] using redA,
      by simpa [ReadFlags.skips, ReadFlags.present] using sameL⟩
  · exact ⟨⟨true, true⟩, by simp [ReadFlags.steps, ReadFlags.present, redA, redL],
      by simp [ReadFlags.skips, ReadFlags.present]⟩

end VLean.K.Judgment.Arithmetic
