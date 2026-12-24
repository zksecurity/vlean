import Proof.K.Family.Constructors.Field
import Proof.K.Judgment.Quotient.Apps
import Proof.K.Judgment.Constants
import Proof.K.Nested.ArrayOps.Reverse

/-! The equation of a recursor rule. A constructor row requests
`DirectRuleCheck` (bus 151). Its provider opens the prefix and the fields and
requests `RecursorRuleCheck` (150), whose provider infers the types of the two
sides and compares them. Both use the types of the block's own slots, so
their judgments hold in the context with those types. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The interpretations of the operators that an equation uses. -/
structure Operators (key : OracleCircuit) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  opening : checkOpening key = true
  abs : Judgment.Binders.ReadsAbs d traces events
  inst : Judgment.Application.ReadsInst d traces events
  levels : Judgment.Constants.ReadsLInstS d traces events
  apps : Judgment.Quotient.ReadsApps d traces events
  concat : Judgment.Stuck.ReadsConcat d traces events
  reverse : Nested.Shift.ReverseReads events (Arrays.readArray d traces)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- `RecursorRuleCheck` at a constant recursor. The binders are those of the
request, not yet split into a prefix and fields. -/
theorem ruleCheck_of_request (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (routing : Judgment.Routing key params pvs traces events)
    {rank : F} (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    {head front indices major binders rhs : F} {arity slot : Nat}
    (constant : readExpr d traces head = .const slot (universes arity 0))
    {front' fields : List VLean.Expr} (shape : Arrays.readArray d traces binders = front' ++ fields)
    (fronts : Arrays.readArray d traces front = front')
    (sent : ((150, [head, front, indices, major, binders, rhs, rank]), (1 : F)) ∈ events) :
    IndexedEquation Γ arity front' fields (Arrays.readArray d traces indices)
      (readExpr d traces head) (readExpr d traces major) (readExpr d traces rhs) := by
  have store := set.store
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (bus_of_inventory set.checked (bus := 150) (members := [ruleCheck]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [ruleCheck, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  -- the two sides
  have recursor := ops.apps (live.request (bus := 61) (message := [c 74, c 67, c 83]) (by decide))
  have applied := ops.apps (live.request (bus := 61) (message := [c 83, c 42, c 17]) (by decide))
  have left := node_app store live (id := 49) (start := 50) (by decide) (by decide)
  rw [show cell r.cur (50 + 1) = cell r.cur 17 from live.column (rhs := c 17) (by decide),
    show cell r.cur (50 + 2) = cell r.cur 58 from live.column (rhs := c 58) (by decide)] at left
  simp only [total] at recursor applied
  rw [recursor, ← List.foldl_append, fronts] at applied
  rw [applied] at left
  have head := node_const store live (id := 74) (start := 75) (by decide) (by decide)
  have levels : d.readLevels (cell r.cur 77) = universes arity 0 :=
    (VLean.Expr.const.inj (head.symm.trans constant)).2
  have shifted := ops.levels (live.request (bus := 109) (message := [c 108, c 77, c 117]) (by decide))
  simp only [total] at shifted
  rw [levels] at shifted
  have length := (list_of_live store live (id := 26) (start := 27) (by decide)).1
  have tail := lamTail_of_request store ops.opening
    (live.request (bus := 106) (message := [c 117, c 30, c 126]) (by decide))
  simp only [total] at tail
  rw [show cell r.cur 30 = cell r.cur (27 + 3) from rfl, ← length, shape] at tail
  have reverse := ops.reverse (live.request (bus := 108) (message := [c 26, c 101]) (by decide))
  have opened := ops.inst (live.request (bus := 10) (message := [c 126, c 101, k 0, c 92]) (by decide))
  simp only [total] at reverse opened
  rw [reverse, shape] at opened
  -- the judgments
  obtain ⟨expectedBound, expected⟩ := routing.ranked (bus := 19) (pre := [cell r.cur 49, cell r.cur 33])
    (by decide) (live.request (bus := 19) (message := [c 49, c 33, c 140]) (by decide))
  obtain ⟨actualBound, actual⟩ := routing.ranked (bus := 19) (pre := [cell r.cur 92, cell r.cur 8])
    (by decide) (live.request (bus := 19) (message := [c 92, c 8, c 143]) (by decide))
  have expected := below.infer (rank_lt expectedBound (live.bound
    (s := ⟨c 6, k (-1) +ₑ c 135 +ₑ (c 140 *ₑ k (-1)), 141, 142⟩) (by decide) live.live)) expected
  have actual := below.infer (rank_lt actualBound (live.bound
    (s := ⟨c 6, k (-1) +ₑ c 135 +ₑ (c 143 *ₑ k (-1)), 144, 145⟩) (by decide) live.live)) actual
  change Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 49)) (readExpr d traces (cell r.cur 33)) at expected
  rw [left] at expected
  refine ⟨_, _, _, _, _, shifted, tail, opened, expected, actual, ?_⟩
  have equal := live.test (value := c 8 +ₑ (c 33 *ₑ k (-1))) (bit := 146) (inverse := 147) (by decide)
  have gate := live.poly (e := k 1 +ₑ (c 146 *ₑ k (-1)) -ₑ c 148) (by decide)
  simp only [total] at gate
  split at equal
  · next same =>
    simp only [total] at same
    refine .inl ?_
    change readExpr d traces (cell r.cur 8) = readExpr d traces (cell r.cur 33)
    rw [show cell r.cur 8 = cell r.cur 33 by grind]
  · have on : cell r.cur 148 = 1 := by rw [equal] at gate; grind
    have active : total params r (c 6 *ₑ c 148) = 1 := by
      simp only [total, on, show cell r.cur 6 = 1 from live.live]
      decide
    have asked : ((21, [cell r.cur 8, cell r.cur 33, 0, cell r.cur 149]), (1 : F)) ∈ events := by
      have sent := live.send (it := ⟨21, [c 8, c 33, k 0, c 149], c 6 *ₑ c 148, 1⟩) (by decide)
      simpa only [emit, List.map_cons, List.map_nil, total, on, show cell r.cur 6 = 1 from live.live,
        Fin.one_mul] using sent
    obtain ⟨equalBound, equals⟩ := routing.ranked (bus := 21) (pre := [cell r.cur 8, cell r.cur 33, 0])
      (by decide) asked
    exact .inr (below.defeq (mode := false) (rank_lt equalBound (live.bound
      (s := ⟨c 6 *ₑ c 148, k (-1) +ₑ c 135 +ₑ (c 149 *ₑ k (-1)), 150, 151⟩) (by decide) active)) equals)

/-- `DirectRuleCheck`: one equation of the recursor, with its own opening of
the motive, the minor premises and the fields. -/
theorem directRule_of_request (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (routing : Judgment.Routing key params pvs traces events)
    {rank : F} (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    {head entry rhs count nf : F} {arity slot : Nat}
    (constant : readExpr d traces head = .const slot (universes arity 0))
    (sent : ((151, [head, entry, rhs, count, nf, rank]), (1 : F)) ∈ events) :
    ∃ front fields openedRhs, front.length = count.val + 1 ∧ fields.length = nf.val ∧
      LocalsAfter (front ++ fields) 0 ∧ CloseLam Abs openedRhs (front ++ fields) (readExpr d traces rhs) ∧
      IndexedEquation Γ arity front fields [] (readExpr d traces head)
        (apps (readExpr d traces entry) fields) (readExpr d traces rhs) := by
  have store := set.store
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (bus_of_inventory set.checked (bus := 151) (members := [directRule]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [directRule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  have front := (list_of_live store live (id := 53) (start := 54) (by decide)).1
  rw [show cell r.cur (54 + 3) = 1 + cell r.cur 15 from
    live.column (rhs := k 1 +ₑ c 15) (by decide), succ_val (live.natBound (by decide))] at front
  have fields := (list_of_live store live (id := 27) (start := 28) (by decide)).1
  rw [show cell r.cur (28 + 3) = cell r.cur 50 from live.column (rhs := c 50) (by decide)] at fields
  have binders := ops.concat (live.request (bus := 60) (message := [c 53, c 27, c 8]) (by decide))
  have ordered := localsAfter_of_request store ops.opening
    (live.request (bus := 64) (message := [c 8, k 0]) (by decide))
  have closed := closeLam_of_request store ops.opening ops.abs
    (live.request (bus := 63) (message := [c 78, c 8, c 69]) (by decide))
  have major := ops.apps (live.request (bus := 61) (message := [c 18, c 27, c 41]) (by decide))
  simp only [total] at binders ordered closed major
  have equation := ruleCheck_of_request set ops routing below constant binders rfl
    (live.request (bus := 150) (message := [c 60, c 53, c 34, c 41, c 8, c 69, c 87]) (by decide))
  simp only [total] at equation
  rw [list_nil store live (id := 34) (start := 35) (by decide) (by decide), major] at equation
  rw [binders] at ordered closed
  exact ⟨_, _, _, front, fields, ordered, closed, equation⟩

end VLean.K.Family.Constructors
