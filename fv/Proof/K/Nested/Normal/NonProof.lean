import Proof.K.Nested.Normal.Bundle

/-! Unit requests of NpNonProof. The result is `nonProofHead` at the view of
the bundle. The row of a constant head reads the view table at a level not
above the bundle's view; no row provides the result of a constant that the
view does not resolve. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)
open CoreSoundness (Names term level)
open LevelNorm (Member on eq need natural)
open Shift (readTerm)
open Occur (bit kind_of_live splitAt)
open scoped Occur
open VLean.Core.Families.Nested.PublicCheck

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem bit_and (a b : Bool) : bit a * bit b = bit (a && b) := by
  cases a <;> cases b <;> decide

/-- The reading of a constant whose entry the view resolves. -/
theorem nonProofHead_const {view : ConLeche.Env} {names : Names}
    (constant : ∀ i, names.constant i = indexNames.constant i) (slot : Nat)
    (us : List VLean.Level) {ci : ConLeche.ConstantInfo} {type : VLean.Expr} {arity : Nat}
    (found : view.find? (indexNames.constant slot) = some ci)
    (count : ci.toConstantVal.levelParams.length = arity)
    (stored : ci.toConstantVal.type = encode ci.toConstantVal.levelParams type) :
    nonProofHead view (term names id (.const slot us)) =
      (us.length == arity && endsInSort (term names id type)) := by
  simp only [term, nonProofHead, constant, found, List.length_map, count, stored, encode]
  rw [endsInSort_term _ names id id type]

/-- A unit NpNonProof request carries con-leche's non-proof head test at
the view of the bundle. -/
theorem npNonProof_of_request (store : Store key params pvs heights traces events d)
    (ends : checkEndsSort key = true) (checked : checkNonProof key = true)
    (lengths : LengthReads d events) {block first : F} {view : Nat → ConLeche.Env}
    (views : ViewReads d traces events block first view) {names : Names}
    (constant : ∀ i, names.constant i = indexNames.constant i) {b e res : F}
    (sent : ((261, [block, first, b, e, res]), (1 : F)) ∈ events) :
    res = bit (nonProofHead (view (stageOf b.val)) (readTerm names d traces e)) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e res with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 261 ≠ 2) sent
    simp only [nphMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [nphLeaf, nphFvar, nphConst, nphApp, nphBody, member, List.map_cons,
        List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    · read_node 2 at 66 with store, live as src
      simp [readTerm, src, term, nonProofHead, bit]
    · read_node 6 at 66 with store, live as src
      simp [readTerm, src, term, nonProofHead, bit]
    · obtain ⟨row, src, kind, _, _, _⟩ := Apps.expr_at store live (start := 66) (by decide)
      have literal := live.poly (e := (k (-9) +ₑ c 67) *ₑ (k (-10) +ₑ c 67)) (by decide)
      simp only [total] at literal
      rcases (babyBear_mul_eq_zero _ _).mp literal with nat | str
      · have tag : cell r.cur 67 = 9 := by grind
        simp [readTerm, src, construct, kind, tag, Core.Primitive.Literal.expr, term,
          nonProofHead, bit]
      · have tag : cell r.cur 67 = 10 := by grind
        simp [readTerm, src, construct, kind, tag, term, nonProofHead, bit]
    · read_node 1 at 66 with store, live as src
      have type := live.column (col := 69) (rhs := c 84) (by decide)
      have result := npEndsSort_of_request store ends names
        (live.request (bus := 262) (message := [c 84, c 81]) (by decide))
      simp only [total] at type result
      rw [type] at src
      simpa only [readTerm, src, term, nonProofHead] using result
    · obtain ⟨code, stage, top⟩ := bundle_of_live live (b := 59) (ps := 111) (low := 132)
        (by decide) (by decide) (by decide)
      have src := const_read store (live.expr (start := 93) (by decide))
        (kind_of_live live (start := 93) (tag := 3) (by decide))
      have slot := live.column (col := 95) (rhs := c 69) (by decide)
      have us := live.column (col := 96) (rhs := c 126) (by decide)
      have length : (d.readLevels (cell r.cur 126)).length = (cell r.cur 130).val :=
        lengths (live.record (bus := 6) (start := 126) (width := 6) (by decide))
      have request := live.request (bus := 240)
        (message := [c 62, c 105, c 108, c 69, c 56, c 117]) (by decide)
      have result := npEndsSort_of_request store ends names
        (live.request (bus := 262) (message := [c 117, c 102]) (by decide))
      have ranged := live.bound
        (s := splitAt 27 (c 59 +ₑ c 108 *ₑ k (-1) +ₑ c 111 *ₑ k (-1)) 140) (by decide) live.live
      have test := live.test (value := c 56 *ₑ k (-1) +ₑ c 130) (bit := 142) (inverse := 143)
        (by decide)
      have product := live.poly (e := c 142 *ₑ c 102 -ₑ c 144) (by decide)
      have out := live.column (col := 114) (rhs := c 144) (by decide)
      simp only [List.map_cons, List.map_nil, total] at slot us request result
      simp only [splitAt, total] at ranged test product out
      have level : (cell r.cur 108).val ≤ stageOf (cell r.cur 59).val :=
        stage ▸ le28 (live.natBound (col := 108) (by decide)) ranged
          (right := cell r.cur 59 + cell r.cur 111 * (-1 : F)) (by grind)
      obtain ⟨ci, found, count, stored⟩ := views.any request _ level (stageOf_le top)
      rw [slot, us] at src
      rw [readTerm, src, nonProofHead_const constant _ _ found count stored, length, ← bit_and,
        ← result, out]
      have same : cell r.cur 56 * (-1 : F) + cell r.cur 130 = cell r.cur 130 - cell r.cur 56 := by
        grind
      simp only [same, Occur.bit_decide_eq] at test
      rw [← test]
      grind
    · read_node 4 at 75 with store, live as src
      have function := live.column (col := 77) (rhs := c 84) (by decide)
      simp only [total] at function
      rw [function] at src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 261) (message := [c 68, c 93, c 65, c 84, c 96]) (by decide)) rfl
      simpa only [readTerm, total, src, term, nonProofHead] using child
    · read_node 5 at 75 with store, live as src
      have body := live.column (col := 78) (rhs := c 66) (by decide)
      simp only [total] at body
      rw [body] at src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 261) (message := [c 59, c 84, c 56, c 66, c 87]) (by decide)) rfl
      simpa only [readTerm, total, src, term, nonProofHead] using child
    · read_node 7 at 75 with store, live as src
      have body := live.column (col := 79) (rhs := c 66) (by decide)
      simp only [total] at body
      rw [body] at src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 261) (message := [c 59, c 84, c 56, c 66, c 87]) (by decide)) rfl
      simpa only [readTerm, total, src, term, nonProofHead] using child
    · read_node 0 at 66 with store, live as src
      simp [readTerm, src, term, nonProofHead, bit]
    · read_node 8 at 66 with store, live as src
      simp [readTerm, src, term, nonProofHead, bit]

end VLean.K.Nested.Normal
