import Proof.K.Family.Recursive.Inventory
import Proof.K.Nested.Occur.IndMember
import Proof.K.Arrays.Get

/-! Unit requests on Occurs (47), IndArgs (57), IndApp (58) and Uniform (77)
give the relations of docs/rules.md §9.3 on the terms and arrays read from
the stores. The occurrence flag is the Boolean of the relation. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)
open Judgment.Stuck (array_nil array_snoc)
open Nested.Occur

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

def ReadsOccurs (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e block b : F}, ((47, [e, block, b]), (1 : F)) ∈ events →
    ∃ v, b = bit v ∧ Occurs (readExpr d traces e) (Arrays.readArray d traces block) v

/-- A zero flag is the absence of the block. -/
theorem ReadsOccurs.absent (h : ReadsOccurs d traces events) {e block : F}
    (sent : ((47, [e, block, 0]), (1 : F)) ∈ events) :
    Occurs (readExpr d traces e) (Arrays.readArray d traces block) false := by
  obtain ⟨v, flag, occurs⟩ := h sent
  cases v with
  | false => exact occurs
  | true => exact ((by decide : (0 : F) ≠ 1) flag).elim

/-- A one flag is an occurrence of the block. -/
theorem ReadsOccurs.present (h : ReadsOccurs d traces events) {e block : F}
    (sent : ((47, [e, block, 1]), (1 : F)) ∈ events) :
    Occurs (readExpr d traces e) (Arrays.readArray d traces block) true := by
  obtain ⟨v, flag, occurs⟩ := h sent
  cases v with
  | false => exact ((by decide : (1 : F) ≠ 0) flag).elim
  | true => exact occurs

/-- The five leaf tests leave only the tags of the leaves. -/
theorem leaf_tag {r : Frame} (live : Active params events occursLeaf r) :
    cell r.cur 25 = 0 ∨ cell r.cur 25 = 1 ∨ cell r.cur 25 = 2 ∨ cell r.cur 25 = 9 ∨
      cell r.cur 25 = 10 := by
  have zero := live.test (value := c 25) (bit := 33) (inverse := 34) (by decide)
  have one := live.tag (col := 25) (tag := 1) (bit := 35) (inverse := 36) (by decide)
  have two := live.tag (col := 25) (tag := 2) (bit := 37) (inverse := 38) (by decide)
  have nine := live.tag (col := 25) (tag := 9) (bit := 39) (inverse := 40) (by decide)
  have ten := live.tag (col := 25) (tag := 10) (bit := 41) (inverse := 42) (by decide)
  by_contra! h
  have sum := live.poly (e := c 33 +ₑ c 35 +ₑ c 37 +ₑ c 39 +ₑ c 41 -ₑ k 1) (by decide)
  have zero : cell r.cur 33 = 0 := by simpa [total, h.1] using zero
  simp only [total, zero, one.2 h.2.1, two.2 h.2.2.1, nine.2 h.2.2.2.1, ten.2 h.2.2.2.2] at sum
  exact (by decide : (0 : F) + 0 + 0 + 0 + 0 - 1 ≠ 0) sum

theorem or_of_flags {a b p out : F} {x y : Bool} (ha : a = bit x) (hb : b = bit y)
    (product : a * b - p = 0) (sum : a + b + p * (-1) - out = 0) : out = bit (x || y) := by
  subst ha hb
  rw [← bit_or]
  grind

theorem readsOccurs (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (members : checkIndMember key = true)
    (tests : SlotTests params events d) : ReadsOccurs d traces events := by
  intro e block b sent
  induction size : sizeOf (readExpr d traces e) using Nat.strong_induction_on
    generalizing e block b with
  | ind _ ih =>
    have below {child block b : F}
        (smaller : sizeOf (readExpr d traces child) < sizeOf (readExpr d traces e))
        (request : ((47, [child, block, b]), (1 : F)) ∈ events) :
        ∃ v, b = bit v ∧ Occurs (readExpr d traces child) (Arrays.readArray d traces block) v :=
      ih _ (size ▸ smaller) request rfl
    clear ih size
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 47) (members := occursMembers) (by simp [rules]))
      (by decide) sent
    simp only [occursMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [occursBinary, occursConst, occursLeaf, occursProj, occursLet, List.map_cons,
        List.map_nil, total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · read_node 4 at 45 with store, live as entry
      have fx := live.column (col := 47) (rhs := c 17) (by decide)
      have fy := live.column (col := 48) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      obtain ⟨x, hx, ox⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 17, c 38, c 54]) (by decide))
      obtain ⟨y, hy, oy⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 26, c 38, c 57]) (by decide))
      refine ⟨x || y, or_of_flags hx hy (live.poly (e := c 54 *ₑ c 57 -ₑ c 60) (by decide))
        (live.poly (e := c 54 +ₑ c 57 +ₑ c 60 *ₑ k (-1) -ₑ c 35) (by decide)), ?_⟩
      rw [entry]
      exact .occurs_app _ _ _ _ _ ox oy
    · have entry := const_read store (live.expr (start := 51) (by decide))
        (live.column (col := 52) (rhs := k 3) (by decide))
      rw [live.column (col := 53) (rhs := c 27) (by decide)] at entry
      obtain ⟨flag, member⟩ := membership_of_tests store members tests
        (live.request (bus := 46) (message := [c 27, c 20, c 17]) (by decide))
      refine ⟨_, flag, ?_⟩
      rw [entry]
      exact .occurs_const _ _ _ _ member
    · read_node 5 at 45 with store, live as entry
      have fx := live.column (col := 47) (rhs := c 17) (by decide)
      have fy := live.column (col := 48) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      obtain ⟨x, hx, ox⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 17, c 38, c 54]) (by decide))
      obtain ⟨y, hy, oy⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 26, c 38, c 57]) (by decide))
      refine ⟨x || y, or_of_flags hx hy (live.poly (e := c 54 *ₑ c 57 -ₑ c 60) (by decide))
        (live.poly (e := c 54 +ₑ c 57 +ₑ c 60 *ₑ k (-1) -ₑ c 35) (by decide)), ?_⟩
      rw [entry]
      exact .occurs_lam _ _ _ _ _ ox oy
    · refine ⟨false, rfl, .occurs_leaf _ _ ?_⟩
      obtain ⟨row, entry, ht, hx, hy, hz⟩ := Nested.Apps.expr_at store live (start := 24)
        (by decide)
      rw [entry]
      rcases leaf_tag live with h | h | h | h | h <;>
        simp [construct, ht, h, Core.Primitive.Literal.expr, occurrenceLeaf]
    · read_node 8 at 27 with store, live as entry
      obtain ⟨x, hx, ox⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 31, c 20, c 17]) (by decide))
      refine ⟨x, hx, ?_⟩
      rw [entry]
      exact .occurs_proj _ _ _ _ _ ox
    · read_node 7 at 45 with store, live as entry
      have fx := live.column (col := 47) (rhs := c 17) (by decide)
      have fv := live.column (col := 48) (rhs := c 60) (by decide)
      have fy := live.column (col := 49) (rhs := c 26) (by decide)
      simp only [total] at fx fv fy
      rw [fx, fv, fy] at entry
      obtain ⟨x, hx, ox⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 17, c 38, c 54]) (by decide))
      obtain ⟨y, hy, oy⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 26, c 38, c 57]) (by decide))
      obtain ⟨v, hv, ov⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 60, c 38, c 69]) (by decide))
      have first := live.poly (e := c 54 *ₑ c 57 -ₑ c 72) (by decide)
      have second := live.poly
        (e := (c 54 +ₑ c 57 +ₑ c 72 *ₑ k (-1)) *ₑ c 69 -ₑ c 73) (by decide)
      have sum := live.poly
        (e := c 54 +ₑ c 57 +ₑ c 69 +ₑ c 72 *ₑ k (-1) +ₑ c 73 *ₑ k (-1) -ₑ c 35) (by decide)
      simp only [total] at first second sum hx hy hv
      refine ⟨x || y || v, ?_, ?_⟩
      · have both : cell r.cur 54 + cell r.cur 57 + cell r.cur 72 * (-1) = bit (x || y) :=
          or_of_flags hx hy first (sub_self _)
        refine or_of_flags (p := cell r.cur 73) both hv second ?_
        grind
      · rw [entry]
        exact .occurs_let _ _ _ _ _ _ _ ox oy ov
    · read_node 6 at 45 with store, live as entry
      have fx := live.column (col := 47) (rhs := c 17) (by decide)
      have fy := live.column (col := 48) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      obtain ⟨x, hx, ox⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 17, c 38, c 54]) (by decide))
      obtain ⟨y, hy, oy⟩ := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 47) (message := [c 26, c 38, c 57]) (by decide))
      refine ⟨x || y, or_of_flags hx hy (live.poly (e := c 54 *ₑ c 57 -ₑ c 60) (by decide))
        (live.poly (e := c 54 +ₑ c 57 +ₑ c 60 *ₑ k (-1) -ₑ c 35) (by decide)), ?_⟩
      rw [entry]
      exact .occurs_pi _ _ _ _ _ ox oy

/-- An IndArgs request: `args` extends the parameters by block-free terms. -/
theorem readsArgs (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (occurs : ReadsOccurs d traces events)
    {args ps block : F} (sent : ((57, [args, ps, block]), (1 : F)) ∈ events) :
    IndArgs (Arrays.readArray d traces args) (Arrays.readArray d traces ps)
      (Arrays.readArray d traces block) := by
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing args ps block with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 57) (members := argsMembers) (by simp [rules]))
      (by decide) sent
    simp only [argsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [argsNil, argsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · exact .ind_args_base _ _
    · have snoc := array_snoc live store (start := 12) (prior := 26) (entry := 40) (by decide)
        (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 26) (by decide))
        (live.column (rhs := c 40) (by decide))
      have prior := ih _ (by rw [← n, snoc]; simp [total])
        (live.request (bus := 57) (message := [c 26, c 33, c 19]) (by decide)) rfl
      have absent := occurs.absent (live.request (bus := 47) (message := [c 40, c 19, k 0])
        (by decide))
      rw [snoc]
      exact .ind_args_snoc _ _ _ _ prior absent

/-- The meaning of an IndApp request. -/
def ReadsApplication (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e block i us ps nidx : F}, ((58, [e, block, i, us, ps, nidx]), (1 : F)) ∈ events →
    IndApp (readExpr d traces e) (Arrays.readArray d traces block) i.val (d.readLevels us)
      (Arrays.readArray d traces ps) nidx.val

theorem readsApplication (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (spines : Spine.checkInventory key = true) (occurs : ReadsOccurs d traces events) :
    ReadsApplication d traces events := by
  intro e block i us ps nidx sent
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
    (checkInventory_bus checked (bus := 58) (members := applicationMembers) (by simp [rules]))
    (by decide) sent
  simp only [applicationMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [application, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have spine := Spine.readsSpine store spines
    (live.request (bus := 15) (message := [c 50, c 59, c 12]) (by decide))
  have head := const_read store (live.expr (start := 59) (by decide))
    (live.column (col := 60) (rhs := k 3) (by decide))
  rw [live.column (col := 61) (rhs := c 26) (by decide),
    live.column (col := 62) (rhs := c 71) (by decide)] at head
  have member := Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 19, c 68, c 77]) (by decide)) (readExpr d traces)
  have entry := const_read store (live.expr (start := 77) (by decide))
    (live.column (col := 78) (rhs := k 3) (by decide))
  rw [live.column (col := 79) (rhs := c 26) (by decide)] at entry
  have arguments := readsArgs store checked occurs
    (live.request (bus := 57) (message := [c 12, c 89, c 19]) (by decide))
  simp only [total] at spine head member entry arguments
  rw [head] at spine
  rw [entry] at member
  obtain ⟨argLen, _⟩ := live.arrayLength store (start := 12) (by decide)
  obtain ⟨paramLen, small⟩ := live.arrayLength store (start := 89) (by decide)
  have sum := live.column (col := 16) (rhs := c 86 +ₑ c 93) (by decide)
  have bound := live.natBound (col := 86) (by decide)
  simp only [total] at sum
  refine .ind_app _ _ _ _ _ _ _ _ _ spine member arguments ?_
  have small : (cell r.cur 93).val < 2 ^ 28 := small
  rw [argLen, paramLen, sum, Fin.val_add]
  change _ = (cell r.cur 93).val + (cell r.cur 86).val
  omega

/-- The meaning of a Uniform request. -/
def ReadsUniform (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e block ps us : F}, ((77, [e, block, ps, us]), (1 : F)) ∈ events →
    Uniform (readExpr d traces e) (Arrays.readArray d traces block) (Arrays.readArray d traces ps)
      (d.readLevels us)

theorem readsUniform (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (occurs : ReadsOccurs d traces events)
    (applied : ReadsApplication d traces events) : ReadsUniform d traces events := by
  intro e block ps us sent
  induction size : sizeOf (readExpr d traces e) using Nat.strong_induction_on
    generalizing e block ps us with
  | ind _ ih =>
    have below {child block ps us : F}
        (smaller : sizeOf (readExpr d traces child) < sizeOf (readExpr d traces e))
        (request : ((77, [child, block, ps, us]), (1 : F)) ∈ events) :
        Uniform (readExpr d traces child) (Arrays.readArray d traces block)
          (Arrays.readArray d traces ps) (d.readLevels us) :=
      ih _ (size ▸ smaller) request rfl
    clear ih size
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 77) (members := uniformMembers) (by simp [rules]))
      (by decide) sent
    simp only [uniformMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [uniformPlain, uniformTarget, uniformBinary, uniformProj, uniformLet,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    · exact .uniform_plain _ _ _ _
        (occurs.absent (live.request (bus := 47) (message := [c 24, c 17, k 0]) (by decide)))
    · exact .uniform_target _ _ _ _ _ (applied (nidx := 0)
        (live.request (bus := 58) (message := [c 24, c 17, c 33, c 36, c 42, k 0]) (by decide)))
    · read_node 4 at 42 with store, live as entry
      have fx := live.column (col := 44) (rhs := c 17) (by decide)
      have fy := live.column (col := 45) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      have x := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 17, c 35, c 57, c 51]) (by decide))
      have y := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 26, c 35, c 57, c 51]) (by decide))
      rw [entry]
      exact .uniform_app _ _ _ _ _ x y
    · read_node 5 at 42 with store, live as entry
      have fx := live.column (col := 44) (rhs := c 17) (by decide)
      have fy := live.column (col := 45) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      have x := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 17, c 35, c 57, c 51]) (by decide))
      have y := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 26, c 35, c 57, c 51]) (by decide))
      rw [entry]
      exact .uniform_lam _ _ _ _ _ x y
    · read_node 6 at 42 with store, live as entry
      have fx := live.column (col := 44) (rhs := c 17) (by decide)
      have fy := live.column (col := 45) (rhs := c 26) (by decide)
      simp only [total] at fx fy
      rw [fx, fy] at entry
      have x := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 17, c 35, c 57, c 51]) (by decide))
      have y := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 26, c 35, c 57, c 51]) (by decide))
      rw [entry]
      exact .uniform_pi _ _ _ _ _ x y
    · read_node 8 at 24 with store, live as entry
      have x := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 28, c 17, c 39, c 33]) (by decide))
      rw [entry]
      exact .uniform_proj _ _ _ _ _ _ x
    · read_node 7 at 42 with store, live as entry
      have fx := live.column (col := 44) (rhs := c 17) (by decide)
      have fv := live.column (col := 45) (rhs := c 64) (by decide)
      have fy := live.column (col := 46) (rhs := c 26) (by decide)
      simp only [total] at fx fv fy
      rw [fx, fv, fy] at entry
      have x := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 17, c 35, c 57, c 51]) (by decide))
      have v := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 64, c 35, c 57, c 51]) (by decide))
      have y := below (by rw [entry]; simp +arith [total])
        (live.request (bus := 77) (message := [c 26, c 35, c 57, c 51]) (by decide))
      rw [entry]
      exact .uniform_let _ _ _ _ _ _ x v y

end VLean.K.Family.Recursive
