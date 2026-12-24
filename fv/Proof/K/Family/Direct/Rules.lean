import Proof.K.Family.Direct.Inventory
import Proof.K.Family.Direct.Helpers
import Proof.K.Judgment.Batch
import Proof.K.Nested.ArrayOps.Reverse
import Spec.Rules.Families.Direct

/-! The equation of a constructor, from the request on bus 151 that its loop
step makes. The provider opens the right-hand side at the prefix and the
fields and requests `RecursorRuleCheck` on bus 150, whose provider infers
both sides of the equation below the declaration's last rank. The types of
the block are available there, so the judgments are read in the staged
context. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request childDifference tagTests const_read)
open Judgment.Stuck (array_nil checkConcat ReadsConcat readsConcat)
open Judgment.Grouped (checkApps ReadsApps readsApps)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The operations that the two rules request without a rank. -/
structure Operations (d : Decoders) (traces : List (Option Trace)) (events : List Event) :
    Prop where
  concat : ReadsConcat d traces events
  apps : ReadsApps d traces events
  shift : Judgment.Constants.ReadsLInstS d traces events
  inst : Judgment.Application.ReadsInst d traces events
  reverse : Nested.Shift.ReverseReads events (Arrays.readArray d traces)
  close : ∀ {e xs out : F}, ((63, [e, xs, out]), (1 : F)) ∈ events →
    CloseLam Abs (readExpr d traces e) (Arrays.readArray d traces xs) (readExpr d traces out)
  locals : ∀ {xs bound : F}, ((64, [xs, bound]), (1 : F)) ∈ events →
    LocalsAfter (Arrays.readArray d traces xs) bound.val
  tail : ∀ {t count out : F}, ((106, [t, count, out]), (1 : F)) ∈ events →
    LamTail (readExpr d traces t) count.val (readExpr d traces out)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- All operations are read from the batch. -/
theorem operations_of_batch (inv : Judgment.Inventory key) (helpers : checkHelpers key = true)
    (apps : checkApps key = true) (reverse : Nested.ArrayOps.checkReverse key = true)
    (batch : Batch key params pvs heights traces events) (slot : Digest → Nat) :
    Operations (Judgment.decoder key params events slot traces) traces events := by
  let d := Judgment.decoder key params events slot traces
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  have store : Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, agrees⟩
  have maxes : LevelNorm.Maxes traces events :=
    fun sent => LevelMax.readsLMaxS (d := Arrays.withLevels d traces) batch inv.levels inv.levelMax rfl sent
  have imaxes : LevelNorm.IMaxes traces events :=
    LevelMax.readsLIMaxS_withLevels batch inv.levels inv.levelMax d
  have abs : Judgment.Binders.ReadsAbs d traces events := Abstraction.readsAbs store inv.abs
  exact {
    concat := readsConcat store inv.concat
    apps := readsApps store apps
    shift := LevelSubstitution.readsLInstS (d := d) store inv.substitution maxes imaxes
    inst := Judgment.inst_of_batch inv batch agrees
    reverse := Nested.ArrayOps.reverseReads store reverse inv.concat
    close := closeLam_of_request store helpers abs
    locals := localsAfter_of_request store helpers
    tail := lamTail_of_request store helpers }

/-- What the provider of `RecursorRuleCheck` says about an equation. The
recursor is a constant at the levels `us`. -/
structure Checked (Γ : Context) (recHead major rhs : VLean.Expr) (prefixVars indices binders : List VLean.Expr) :
    Prop where
  check : ∃ slot us shiftedRhs tail reduct actual expected, recHead = .const slot us ∧
    LInstS rhs us shiftedRhs ∧ LamTail shiftedRhs binders.length tail ∧
    Inst tail binders.reverse 0 reduct ∧
    Infer Γ.1 Γ.2 (.app (apps recHead (prefixVars ++ indices)) major) expected ∧
    Infer Γ.1 Γ.2 reduct actual ∧ Converts Γ actual expected

/-- The provider of bus 150, below any limit on its rank. -/
theorem checked_of_request {limit : Nat}
    (store : Store key params pvs heights traces events d)
    (checked : checkEquations key = true) (ops : Operations d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {recHead prefixVars indices major binders rhs rank : F} (le : rank.val ≤ limit)
    (sent : ((150, [recHead, prefixVars, indices, major, binders, rhs, rank]), (1 : F)) ∈ events) :
    Checked Γ (readExpr d traces recHead) (readExpr d traces major) (readExpr d traces rhs)
      (Arrays.readArray d traces prefixVars) (Arrays.readArray d traces indices)
      (Arrays.readArray d traces binders) := by
  obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch
    (Bool.and_eq_true_iff.mp checked).2 (by decide) sent
  rw [List.mem_singleton] at hm
  subst hm
  simp only [equationRule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have live : cell r.cur 6 = 1 := h.live
  have head := const_read store (h.expr (start := 74) (by decide)) (h.column (rhs := k 3) (by decide))
  have lhs := store.app (h.expr (start := 49) (by decide)).fields (h.column (rhs := k 4) (by decide))
  have fn : cell r.cur 51 = cell r.cur 17 := h.column (rhs := c 17) (by decide)
  have arg : cell r.cur 52 = cell r.cur 58 := h.column (rhs := c 58) (by decide)
  have first := ops.apps (h.request (message := [c 74, c 67, c 83]) (by decide))
  have second := ops.apps (h.request (message := [c 83, c 42, c 17]) (by decide))
  have shift := ops.shift (h.request (message := [c 108, c 77, c 117]) (by decide))
  have tail := ops.tail (h.request (message := [c 117, c 30, c 126]) (by decide))
  have reversed := ops.reverse (h.request (message := [c 26, c 101]) (by decide))
  have inst := ops.inst (h.request (message := [c 126, c 101, k 0, c 92]) (by decide))
  have length := (h.arrayLength store (start := 26) (by decide)).1
  obtain ⟨lhsBound, lhsProvider⟩ := routing.ranked (bus := 19) (pre := [cell r.cur 49, cell r.cur 33])
    (by decide) (h.request (message := [c 49, c 33, c 140]) (by decide))
  obtain ⟨rhsBound, rhsProvider⟩ := routing.ranked (bus := 19) (pre := [cell r.cur 92, cell r.cur 8])
    (by decide) (h.request (message := [c 92, c 8, c 143]) (by decide))
  have lhsLt : (cell r.cur 140).val < (cell r.cur 135).val :=
    h.child_lt (parent := 135) (child := 140) (lo := 141) (hi := 142) (by decide) (by decide) lhsBound
  have rhsLt : (cell r.cur 143).val < (cell r.cur 135).val :=
    h.child_lt (parent := 135) (child := 143) (lo := 144) (hi := 145) (by decide) (by decide) rhsBound
  have left := ih.infer (lhsLt.trans_le le) lhsProvider
  have right := ih.infer (rhsLt.trans_le le) rhsProvider
  simp only [total] at first second shift tail reversed inst
  simp only [Nat.reduceAdd] at length head
  simp only [Decoders.reading] at left right
  rw [lhs, fn, arg, second, first] at left
  rw [reversed] at inst
  rw [← length] at tail
  refine ⟨⟨_, _, _, _, _, _, readExpr d traces (cell r.cur 33), head, shift, tail, inst, ?_, right, ?_⟩⟩
  · simpa only [apps, List.foldl_append] using left
  · have test := h.test (value := c 8 +ₑ c 33 *ₑ k (-1)) (bit := 146) (inverse := 147) (by decide)
    have gate := h.poly (e := (k 1 +ₑ c 146 *ₑ k (-1)) -ₑ c 148) (by decide)
    simp only [total] at test gate
    by_cases same : cell r.cur 8 = cell r.cur 33
    · exact .inl (congrArg _ same)
    · have ne : cell r.cur 8 + cell r.cur 33 * -1 ≠ 0 := fun eq => same (by grind)
      have off : cell r.cur 146 = 0 := test.trans (ite_eq_right ne)
      have on : cell r.cur 148 = 1 := by rw [off] at gate; grind
      have request : ((21, [cell r.cur 8, cell r.cur 33, 0] ++ [cell r.cur 149]), (1 : F)) ∈ events := by
        simpa [emit, total, live, on] using
          h.send (it := ⟨21, [c 8, c 33, k 0, c 149], c 6 *ₑ c 148, 1⟩) (by decide)
      obtain ⟨bound, provider⟩ := routing.ranked (bus := 21) (by decide) request
      have diff := h.bound (s := ⟨c 6 *ₑ c 148, childDifference 135 149, 150, 151⟩) (by decide)
        (by simp [total, live, on])
      have lt : (cell r.cur 149).val < (cell r.cur 135).val :=
        (Range.lt28 bound (h.natBound (col := 135) (by decide)) diff
          (Range.strictDifferenceMatches_sound (diff := childDifference 135 149) (left := c 149)
            (right := c 135) (by decide))).1
      exact .inr (ih.defeq (mode := false) (lt.trans_le le) provider)

/-- The equation of the constructor that a unit request on bus 151 names.
Only the number of fields and of constructors enter from the request. -/
theorem equation_of_request {limit : Nat}
    (store : Store key params pvs heights traces events d)
    (checked : checkEquations key = true) (ops : Operations d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {recHead entry rhs count fields rank : F} (le : rank.val ≤ limit)
    (sent : ((151, [recHead, entry, rhs, count, fields, rank]), (1 : F)) ∈ events)
    {b : Block} {m : Member} {ctor : Constructor}
    (ctors : count.val = m.ctors.length) (arity : fields.val = ctor.numFields)
    (head : readExpr d traces recHead =
      .const m.recursor.index (universes (b.numUniverses + b.large.toNat) 0))
    (constructor : readExpr d traces entry =
      .const ctor.index (universes b.numUniverses b.large.toNat))
    (body : readExpr d traces rhs = ctor.rhs) :
    ∃ prefixVars fields openedRhs, DirectEquation Γ b m ctor prefixVars fields openedRhs := by
  obtain ⟨m', hm, r, h, payload⟩ := provider_of_request store.batch
    (Bool.and_eq_true_iff.mp checked).1 (by decide) sent
  rw [List.mem_singleton] at hm
  subst hm
  simp only [directRule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have joined := ops.concat (h.request (message := [c 53, c 27, c 8]) (by decide))
  have ordered := ops.locals (h.request (message := [c 8, k 0]) (by decide))
  have closed := ops.close (h.request (message := [c 78, c 8, c 69]) (by decide))
  have major := ops.apps (h.request (message := [c 18, c 27, c 41]) (by decide))
  have noIndices := array_nil h store (start := 34) (by decide) (h.poly (e := c 35) (by decide))
  have prefixLength := (h.arrayLength store (start := 53) (by decide)).1
  have fieldLength := (h.arrayLength store (start := 27) (by decide)).1
  have prefixCount : cell r.cur 57 = 1 + cell r.cur 15 := h.column (rhs := k 1 +ₑ c 15) (by decide)
  have fieldCount : cell r.cur 31 = cell r.cur 50 := h.column (rhs := c 50) (by decide)
  have check := (checked_of_request store checked ops routing ih le
    (h.request (message := [c 60, c 53, c 34, c 41, c 8, c 69, c 87]) (by decide))).check
  simp only [total] at joined ordered closed major check
  simp only [Nat.reduceAdd, prefixCount, fieldCount] at prefixLength fieldLength
  rw [joined] at ordered closed check
  rw [valAddOne (h.natBound (col := 15) (by decide)), ctors] at prefixLength
  rw [arity] at fieldLength
  obtain ⟨slot, us, shifted, tail, reduct, actual, expected, isConst, shift, tailed, inst, left, right,
    converts⟩ := check
  rw [head] at isConst left
  obtain ⟨-, rfl⟩ := VLean.Expr.const.inj isConst
  rw [noIndices, major, constructor] at left
  rw [body] at closed shift
  exact ⟨_, _, _, {
    prefixCount := prefixLength
    fieldCount := fieldLength
    localOrder := ordered
    bodyShape := closed
    check := ⟨shifted, tail, reduct, actual, expected, shift, tailed, inst, left, right, converts⟩ }⟩

end VLean.K.Family.Direct
