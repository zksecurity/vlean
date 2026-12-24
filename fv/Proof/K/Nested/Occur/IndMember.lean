import Proof.K.Nested.Occur.Rows
import Proof.K.Judgment.Stuck.Concat

/-! The two IndMember rules in AIR 220 supply the membership reads used by
NpOcc and NpMent. Only the slot pairs tested by these rows need to reflect equality. -/

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request tagTests)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (Member on eq need)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def indMemberNil : Member :=
  { air := 220, selector := 0, mult := 96, bus := 46, message := [c 19, c 12, k 0],
    zeros := [on 0 (c 13)], reads := [arrayRecord 0 12], splits := [] }

def slotDifference : Swirl.Expr := c 22 +ₑ c 65 *ₑ k (-1)

def indMemberSnoc : Member :=
  { air := 220, selector := 1, mult := 97, bus := 46, message := [c 22, c 15, c 12],
    zeros := [eq 1 16 (k 1), eq 1 17 (c 58), eq 1 18 (c 46), kind 1 46 3, eq 1 48 (c 65)] ++
      tagTests 1 slotDifference 89 90 ++
      [on 1 (c 89 *ₑ c 55 -ₑ c 91), on 1 (c 55 +ₑ c 89 +ₑ c 91 *ₑ k (-1) -ₑ c 12)],
    reads := [arrayRecord 1 15, exprRecord 1 46, need 1 46 [c 22, c 58, c 55]], splits := [] }

def indMemberMembers := [indMemberNil, indMemberSnoc]

def checkIndMember (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 46 indMemberMembers

/-- The address reader may identify unused indices. The only equalities
reflected here are comparisons between a constant and a membership query. -/
def SlotTests (params : Array F) (events : List Event) (d : Decoders) : Prop :=
  ∀ {r : Frame}, Judgment.Normal.Active params events indMemberSnoc r →
    d.slot (cell r.cur 65) = d.slot (cell r.cur 22) → cell r.cur 65 = cell r.cur 22

theorem membership_of_tests {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Store key params pvs heights traces events d) (checked : checkIndMember key = true)
    (tests : SlotTests params events d) :
    ∀ {s xs b : F}, ((46, [s, xs, b]), (1 : F)) ∈ events →
      b = bit ((readSlots d traces xs).contains (d.slot s)) ∧
        Core.IndMember (d.slot s) (Arrays.readArray d traces xs)
          ((readSlots d traces xs).contains (d.slot s)) := by
  unfold readSlots
  intro s xs b sent
  induction rank : (Arrays.readArray d traces xs).length using Nat.strong_induction_on generalizing xs b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 46 ≠ 2) sent
    simp only [indMemberMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [indMemberNil, indMemberSnoc, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have nil := array_nil live store (start := 12) (by decide) (live.poly (e := c 13) (by decide))
      rw [nil]
      exact ⟨rfl, .ind_member_nil _⟩
    · have snoc := array_snoc live store (start := 15) (prior := 58) (entry := 46) (by decide)
        (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 58) (by decide))
        (live.column (rhs := c 46) (by decide))
      read_node 3 at 46 with store, live as entry
      have slot := live.column (col := 48) (rhs := c 65) (by decide)
      simp only [total] at slot
      rw [slot] at entry
      have shorter : (Arrays.readArray d traces (cell r.cur 58)).length <
          (Arrays.readArray d traces (cell r.cur 15)).length := by simp [snoc]
      obtain ⟨prev, chain⟩ := ih _ (rank ▸ shorter)
        (live.request (bus := 46) (message := [c 22, c 58, c 55]) (by decide)) rfl
      simp only [total] at prev chain
      have test := live.test (value := slotDifference) (bit := 89) (inverse := 90)
        (by intro z hz; simp only [indMemberSnoc, List.mem_append, List.mem_cons]; tauto)
      have equal : total params r slotDifference = 0 ↔ d.slot (cell r.cur 65) = d.slot (cell r.cur 22) := by
        simp only [slotDifference, total]
        constructor
        · intro e
          exact congrArg d.slot (show cell r.cur 65 = cell r.cur 22 by grind)
        · intro e
          have same := tests live e
          simp only [same]
          grind
      have hit : cell r.cur 89 = bit (([d.slot (cell r.cur 65)] : List Nat).contains (d.slot (cell r.cur 22))) := by
        by_cases same : d.slot (cell r.cur 65) = d.slot (cell r.cur 22)
        · simpa [same, equal, bit] using test
        · simpa [same, Ne.symm same, equal, bit] using test
      have product := live.poly (e := c 89 *ₑ c 55 -ₑ c 91) (by decide)
      have out := live.poly (e := c 55 +ₑ c 89 +ₑ c 91 *ₑ k (-1) -ₑ c 12) (by decide)
      simp only [total, prev, hit] at product out
      constructor
      · simp only [snoc, entry, constantSlots, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.contains_append, ← bit_or]
        grind [constantSlots]
      · rw [snoc, entry]
        simpa [constantSlots, Bool.or_comm, eq_comm] using
          Core.IndMember.ind_member_snoc _ (d.slot (cell r.cur 65)) (d.readLevels (cell r.cur 49)) _ _ chain

theorem indMemberReads_of_tests {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Store key params pvs heights traces events d) (checked : checkIndMember key = true)
    (tests : SlotTests params events d) : IndMemberReads events d.slot (Arrays.readArray d traces) := by
  intro s xs b sent
  exact (membership_of_tests store checked tests sent).1

theorem membership_of_inventory {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Store key params pvs heights traces events d) (checked : checkIndMember key = true)
    (injective : Function.Injective d.slot) :
    ∀ {s xs b : F}, ((46, [s, xs, b]), (1 : F)) ∈ events →
      b = bit ((readSlots d traces xs).contains (d.slot s)) ∧
        Core.IndMember (d.slot s) (Arrays.readArray d traces xs)
          ((readSlots d traces xs).contains (d.slot s)) :=
  membership_of_tests store checked (fun _ e => injective e)

theorem indMemberReads_of_inventory {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {d : Decoders}
    (store : Store key params pvs heights traces events d) (checked : checkIndMember key = true)
    (injective : Function.Injective d.slot) : IndMemberReads events d.slot (Arrays.readArray d traces) := by
  intro s xs b sent
  exact (membership_of_inventory store checked injective sent).1

end VLean.K.Nested.Occur
