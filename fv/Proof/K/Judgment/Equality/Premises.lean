import Proof.K.Judgment.Equality.Inventory
import Proof.K.Expressions.Rows

/-! What a routed provider of a DefEq rule AIR fixes, and how its judgment
premises reach the induction hypothesis. A premise is a unit request on a
judgment bus. Routing gives its provider row in the same evaluation, the
provider inventory bounds its rank, and the difference split of the
requesting row places that rank strictly below the row's own. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below guardedZero record)
open Expressions (Batch)

/-- Store facts used by the equality rules, indexed by the requested
record. A premise and its conclusion read the same term at an index. -/
structure ReadsTerms (d : Reading) (events : List Event) : Prop where
  lbr : ∀ {i tag x y z l f p a : F},
    ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events → (d.expr i).lbr = l.val
  app : ∀ {i x y z l f p a : F},
    ((3, [i, 4, x, y, z, l, f, p, a]), (1 : F)) ∈ events →
      d.expr i = .app (d.expr x) (d.expr y)
  sort : ∀ {i x y z l f p a : F},
    ((3, [i, 2, x, y, z, l, f, p, a]), (1 : F)) ∈ events → d.expr i = .sort (d.level x)

/-- Interpretation of the Shape guard, bus 154, on the unit requests that
are actually issued. The bus carries no rank, so the three ranked judgments
of the induction hypothesis do not cover it. Its providers are the two
members of AIR 236, which read the spine, array, slot and NatOp stores. -/
def ShapeGuards (d : Reading) (Γ : Context) (events : List Event) : Prop :=
  ∀ {x : F}, ((154, [x]), (1 : F)) ∈ events → Shape Γ.1 (d.expr x)

/-- Interpretation of level normalization, bus 142, on the unit requests
that are actually issued. The bus carries no rank. Its providers are three
members of AIR 229. -/
def LevelNorms (d : Reading) (events : List Event) : Prop :=
  ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events → LNorm (d.level u) (d.level n)

/-- A base rule whose premises are already derived. -/
theorem base {Γ : Context} {f : Recursive.Fact}
    (rule : Recursive.BaseRow Γ.1 (Recursive.Full Γ.1 Γ.2) f) : Recursive.Full Γ.1 Γ.2 f :=
  .step _ (.core (.base rule)) (fun _ premise => premise)

theorem cols9 (a : Array F) (s : Nat) :
    L.cols a s 9 = [cell a s, cell a (s + 1), cell a (s + 2), cell a (s + 3), cell a (s + 4),
      cell a (s + 5), cell a (s + 6), cell a (s + 7), cell a (s + 8)] := rfl

/-- A unit request on a judgment bus has a provider row in the same
evaluation, and the last field of its message is a 28-bit rank. -/
theorem routed {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {pre : List F} {rank : F}
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (onBus : IsJudgmentBus bus)
    (sent : ((bus, pre ++ [rank]), (1 : F)) ∈ events) :
    HasProvider key params pvs traces events bus (pre ++ [rank]) ∧ rank.val < 2 ^ 28 := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have provider := provider_of_request (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
    routing batch.evaluation balanced boundaryBus onBus sent
  refine ⟨provider, Ranks.MatchedProvider.rank_lt ranks ?_ batch.bounds provider.matched⟩
  rcases onBus with rfl | rfl | rfl <;> rfl

/-- A live row of a rule AIR in the evaluated batch. -/
structure Active (rule : Rule) (a : Air) (params : Array F) (r : Frame)
    (out events : List Event) : Prop where
  matched : rule.matches a = true
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell r.cur 0 = 1

section Row

variable {rule : Rule} {a : Air} {params : Array F} {r : Frame} {out events : List Event}

theorem Active.zero (h : Active rule a params r out events) {e : Swirl.Expr}
    (mem : e ∈ rule.zeros) : total params r e = 0 :=
  L.row_zero h.accepted (rule.zero_mem h.matched mem)

theorem Active.column (h : Active rule a params r out events) (i : Nat) (rhs : Swirl.Expr)
    (mem : eq i rhs ∈ rule.zeros) : cell r.cur i = total params r rhs := by
  have z := h.zero mem
  simp only [eq, guardedZero, total, h.live, Fin.one_mul] at z
  grind

theorem Active.send (h : Active rule a params r out events) {it : Interaction}
    (mem : it ∈ rule.reads) : emit params r it ∈ events :=
  h.included _ (L.row_emit h.accepted (rule.read_mem h.matched mem))

theorem Active.recordAt (h : Active rule a params r out events) {start : Nat}
    (mem : Point.record 3 start 9 ∈ rule.reads) :
    ((3, L.cols r.cur start 9), (1 : F)) ∈ events := by
  simpa only [emit, Point.record, List.map_map, Function.comp_def, total, h.live, L.cols] using
    h.send mem

/-- The term of a requested record is closed when the row zeroes its
loose-bound field, the sixth of the nine columns. -/
theorem Active.closed (h : Active rule a params r out events) {d : Reading}
    (store : ReadsTerms d events) {start : Nat} (mem : Point.record 3 start 9 ∈ rule.reads)
    (zero : guardedZero 0 (.cur (start + 5)) ∈ rule.zeros) :
    (d.expr (cell r.cur start)).lbr = 0 := by
  have sent := h.recordAt mem
  rw [cols9] at sent
  have z := h.zero zero
  simp only [guardedZero, total, h.live, Fin.one_mul] at z
  rw [store.lbr sent, z]
  rfl

/-- A requested record whose tag and first two fields are fixed by the row
reads as the application of the terms at those two columns. -/
theorem Active.app (h : Active rule a params r out events) {d : Reading}
    (store : ReadsTerms d events) {start function argument : Nat}
    (mem : Point.record 3 start 9 ∈ rule.reads)
    (tag : eq (start + 1) (.lit 4) ∈ rule.zeros)
    (first : eq (start + 2) (.cur function) ∈ rule.zeros)
    (second : eq (start + 3) (.cur argument) ∈ rule.zeros) :
    d.expr (cell r.cur start) =
      .app (d.expr (cell r.cur function)) (d.expr (cell r.cur argument)) := by
  have sent := h.recordAt mem
  rw [cols9, h.column _ _ tag, h.column _ _ first, h.column _ _ second] at sent
  simp only [total] at sent
  exact store.app sent

/-- A requested record whose tag and first field are fixed by the row
reads as the sort of the level at that column. -/
theorem Active.sort (h : Active rule a params r out events) {d : Reading}
    (store : ReadsTerms d events) {start level : Nat}
    (mem : Point.record 3 start 9 ∈ rule.reads)
    (tag : eq (start + 1) (.lit 2) ∈ rule.zeros)
    (first : eq (start + 2) (.cur level) ∈ rule.zeros) :
    d.expr (cell r.cur start) = .sort (d.level (cell r.cur level)) := by
  have sent := h.recordAt mem
  rw [cols9, h.column _ _ tag, h.column _ _ first] at sent
  simp only [total] at sent
  exact store.sort sent

/-- A normalization request under the row gate. -/
theorem Active.norm (h : Active rule a params r out events) {d : Reading}
    (norms : LevelNorms d events) {level normal : Nat}
    (mem : ⟨142, [.cur level, .cur normal], .cur 0, 1⟩ ∈ rule.reads) :
    LNorm (d.level (cell r.cur level)) (d.level (cell r.cur normal)) :=
  norms (by simpa only [emit, List.map_cons, List.map_nil, total, h.live] using h.send mem)

/-- A Shape request whose count is one on this row. -/
theorem Active.shape (h : Active rule a params r out events) {d : Reading} {Γ : Context}
    (guards : ShapeGuards d Γ events) {col : Nat} {count : Swirl.Expr}
    (mem : ⟨154, [.cur col], count, 1⟩ ∈ rule.reads) (on : total params r count = 1) :
    Shape Γ.1 (d.expr (cell r.cur col)) :=
  guards (by simpa only [emit, List.map_cons, List.map_nil, total, on] using h.send mem)

/-- The gate of an optional premise is one, or it is zero and the two
identifiers agree. -/
theorem Active.gate (h : Active rule a params r out events)
    {left right indicator gate : Nat}
    (mem : ∀ e ∈ Equality.optional left right indicator gate, e ∈ rule.zeros) :
    cell r.cur gate = 1 ∨ (cell r.cur gate = 0 ∧ cell r.cur left = cell r.cur right) := by
  have agree := h.zero (mem (guardedZero 0 (.mul (.add (.cur left)
    (.mul (.cur right) (.lit (-1)))) (.cur indicator))) (by simp [Equality.optional]))
  have enabled := h.zero (mem (.sub (.mul (.cur 0) (.add (.lit 1)
    (.mul (.cur indicator) (.lit (-1))))) (.cur gate)) (by simp [Equality.optional]))
  have bit := h.zero (mem (.mul (.cur gate) (.add (.lit (-1)) (.cur gate)))
    (by simp [Equality.optional]))
  simp only [guardedZero, total, h.live, Fin.one_mul] at agree enabled bit
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
  · refine .inr ⟨off, ?_⟩
    have indicatorOne : cell r.cur indicator = 1 := by grind
    rw [indicatorOne] at agree
    grind
  · exact .inl (by grind)

/-- The rank of a premise requested under an active gate is strictly below
the rank of the row. Both ranks and their difference are range-checked. -/
theorem Active.child_lt (h : Active rule a params r out events)
    (bounds : Range.LookupBounds events) {gate child low high : Nat}
    (mem : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (on : cell r.cur gate = 1) (childBound : (cell r.cur child).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur rule.header.rank).val :=
  (Range.lt28 childBound
    (Range.split_of_row bounds h.accepted h.included (rule.rank_split h.matched) h.live).2
    (Range.split_of_row bounds h.accepted h.included (rule.split_mem h.matched mem) on).2
    (Range.strictDifferenceMatches_sound
      (diff := childDiff rule.header.rank child) (left := .cur child)
      (right := .cur rule.header.rank)
      (by simp [Range.strictDifferenceMatches, childDiff]))).1

end Row

section Premise

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {rule : Rule} {a : Air} {r : Frame} {out : List Event} {d : Reading} {Γ : Context}

/-- A DefEq request under an active gate, in the mode of the strict gate.
The induction hypothesis applies to its routed provider at a smaller rank. -/
theorem Active.defeq (h : Active rule a params r out events)
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (ih : Below key params pvs traces events d Γ (cell r.cur rule.header.rank).val)
    {gate left right child low high : Nat} {strict : Bool}
    (read : ⟨21, [.cur left, .cur right, .cur rule.header.strictGate, .cur child],
      .cur gate, 1⟩ ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (strictGate : cell r.cur rule.header.strictGate = if strict then 1 else 0)
    (on : cell r.cur gate = 1) :
    DefEq Γ.1 Γ.2 (d.expr (cell r.cur left)) (d.expr (cell r.cur right)) strict := by
  have sent : ((21, [cell r.cur left, cell r.cur right, if strict then 1 else 0,
      cell r.cur child]), (1 : F)) ∈ events := by
    simpa only [emit, List.map_cons, List.map_nil, total, on, strictGate] using h.send read
  obtain ⟨provider, bound⟩ := routed batch routing ranks (.inr (.inr rfl))
    (pre := [cell r.cur left, cell r.cur right, if strict then 1 else 0]) sent
  exact ih.defeq (h.child_lt batch.bounds split on bound) provider

/-- The comparison that `Rule::defeq_optional` omits exactly when the two
identifiers are equal. Equal identifiers read the same term. -/
theorem Active.unlessSame (h : Active rule a params r out events)
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (ih : Below key params pvs traces events d Γ (cell r.cur rule.header.rank).val)
    {gate left right indicator child low high : Nat} {strict : Bool}
    (zeros : ∀ e ∈ Equality.optional left right indicator gate, e ∈ rule.zeros)
    (read : ⟨21, [.cur left, .cur right, .cur rule.header.strictGate, .cur child],
      .cur gate, 1⟩ ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (strictGate : cell r.cur rule.header.strictGate = if strict then 1 else 0)
    (differ : d.expr (cell r.cur left) ≠ d.expr (cell r.cur right)) :
    DefEq Γ.1 Γ.2 (d.expr (cell r.cur left)) (d.expr (cell r.cur right)) strict := by
  rcases h.gate zeros with on | ⟨_, same⟩
  · exact h.defeq batch routing ranks ih read split strictGate on
  · exact absurd (congrArg d.expr same) differ

/-- A Red request under an active gate. -/
theorem Active.red (h : Active rule a params r out events)
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (ih : Below key params pvs traces events d Γ (cell r.cur rule.header.rank).val)
    {gate left right child low high : Nat}
    (read : ⟨20, [.cur left, .cur right, .cur child], .cur gate, 1⟩ ∈ rule.reads)
    (split : childSplit gate rule.header.rank child low high ∈ rule.splits)
    (on : cell r.cur gate = 1) :
    Red Γ.1 Γ.2 (d.expr (cell r.cur left)) (d.expr (cell r.cur right)) := by
  have sent : ((20, [cell r.cur left, cell r.cur right, cell r.cur child]), (1 : F)) ∈
      events := by
    simpa only [emit, List.map_cons, List.map_nil, total, on] using h.send read
  obtain ⟨provider, bound⟩ := routed batch routing ranks (.inr (.inl rfl))
    (pre := [cell r.cur left, cell r.cur right]) sent
  exact ih.red (h.child_lt batch.bounds split on bound) provider

end Premise

/-- What a provider of a rule AIR fixes before its premises are read: the
row is live, the message holds the two operand columns and the rank
column, and the requested mode is allowed by the strict flag. -/
structure Opened (rule : Rule) (a : Air) (params : Array F) (r : Frame)
    (out events : List Event) (x y k : F) (mode : Bool) : Prop where
  active : Active rule a params r out events
  left : x = cell r.cur rule.header.left
  right : y = cell r.cur rule.header.right
  rank : k = cell r.cur rule.header.rank
  strict : ∃ strict : Bool,
    cell r.cur rule.header.strictGate = (if strict then 1 else 0) ∧
      (mode = false ∨ strict = true)

/-- Either provider of a listed rule AIR opens its row. The provider of
mode one is live only under the strict gate, which forces both the row
gate and the strict flag. -/
theorem opened {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {mode : Bool} {rule : Rule}
    (inventory : checkEquality key = true) (listed : rule ∈ rules)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = rule.header.air) :
    Opened rule a params (frameAt trace pv j) out events x y k mode := by
  have matched := matches_at inventory listed (air ▸ provider.airAt)
  have zero {e : Swirl.Expr} (mem : e ∈ rule.header.zeros) :
      total params (frameAt trace pv j) e = 0 :=
    L.row_zero provider.accepted (rule.header_zero matched mem)
  have gateBit := zero (e := .mul (.cur 0) (.add (.lit (-1)) (.cur 0)))
    (by simp [Header.zeros])
  have strictBit := zero (e := guardedZero 0 (.mul (.cur rule.header.strict)
    (.add (.lit (-1)) (.cur rule.header.strict)))) (by simp [Header.zeros])
  have product := zero (e := .sub (.mul (.cur 0) (.cur rule.header.strict))
    (.cur rule.header.strictGate)) (by simp [Header.zeros])
  simp only [guardedZero, total] at gateBit strictBit product
  obtain ⟨m, _, _, msg⟩ := provider.received
  have payload : route.message.map (total params (frameAt trace pv j)) =
      [x, y, if mode then 1 else 0, k] := congrArg (fun e : Event => e.1.2) msg
  have live := provider.live
  rcases provides listed provider.listed air with ⟨message, gate⟩ | ⟨message, gate⟩
  · rw [message] at payload
    rw [gate] at live
    simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
    obtain ⟨left, right, modeEq, rank⟩ := payload
    have modeFalse : mode = false := by
      cases mode
      · rfl
      · exact absurd modeEq (by decide)
    refine ⟨⟨matched, provider.accepted, provider.included, live⟩, left.symm, right.symm,
      rank.symm, ?_⟩
    rw [live, Fin.one_mul] at strictBit product
    rcases (babyBear_mul_eq_zero _ _).mp strictBit with off | on
    · exact ⟨false, by grind, .inl modeFalse⟩
    · exact ⟨true, by grind, .inr rfl⟩
  · rw [message] at payload
    rw [gate] at live
    simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
    obtain ⟨left, right, _, rank⟩ := payload
    rw [live] at product
    have rowLive : cell (frameAt trace pv j).cur 0 = 1 := by
      rcases (babyBear_mul_eq_zero _ _).mp gateBit with off | on
      · rw [off, Fin.zero_mul] at product
        exact absurd product (by decide)
      · grind
    exact ⟨⟨matched, provider.accepted, provider.included, rowLive⟩, left.symm, right.symm,
      rank.symm, true, live, .inr rfl⟩

#print axioms routed
#print axioms opened
#print axioms Active.defeq
#print axioms Active.red
#print axioms Active.unlessSame

end VLean.K.Judgment.Equality
