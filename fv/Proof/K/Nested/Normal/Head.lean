import Proof.K.Nested.Normal.Inventory
import Proof.K.Nested.Occur.Rows
import Proof.K.Nested.Shift
import Spec.Rules.Families.NestedPublicNormalization

/-! Unit requests of NpHR and NpEndsSort. Both relations are read on the
con-leche translation of the stored terms at any name assignment. The only
external reading is NpInst1, by its checked provider inventory. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open LevelNorm (on eq need natural)
open Shift (readTerm)
open Occur (bit kind_of_live excluded_of_live)
open scoped Occur
open VLean.Core.Families.Nested.PublicCheck (HeadReduction endsInSort)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- A unit NpHR request is a head reduction between the decoded terms. -/
theorem npHR_of_request (store : Store key params pvs heights traces events d)
    (checked : checkHR key = true) (one : Shift.checkOne key = true) (names : Names)
    {h e e2 : F} (sent : ((255, [h, e, e2]), (1 : F)) ∈ events) :
    HeadReduction (readTerm names d traces e) (readTerm names d traces e2) := by
  induction rank : h.val using Nat.strong_induction_on generalizing h e e2 with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 255 ≠ 2) sent
    simp only [hrMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [hrRefl, hrBeta, hrZeta, hrApp, hrTrans, member, List.map_cons, List.map_nil,
        total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · exact .refl _
    · read_node 4 at 74 with store, live as src
      read_node 5 at 95 with store, live as fn
      have function := live.column (col := 76) (rhs := c 95) (by decide)
      have argument := live.column (col := 77) (rhs := c 56) (by decide)
      have body := live.column (col := 98) (rhs := c 65) (by decide)
      have inst := Shift.npInst1_of_request store one names
        (live.request (bus := 165) (message := [c 65, c 56, k 0, c 83]) (by decide))
      simp only [total] at function argument body inst
      rw [function, argument, fn, body] at src
      rw [inst]
      simp only [readTerm, src, term]
      exact .beta _ _ _
    · read_node 7 at 65 with store, live as src
      have value := live.column (col := 68) (rhs := c 95) (by decide)
      have body := live.column (col := 69) (rhs := c 56) (by decide)
      have inst := Shift.npInst1_of_request store one names
        (live.request (bus := 165) (message := [c 56, c 95, k 0, c 74]) (by decide))
      simp only [total] at value body inst
      rw [value, body] at src
      rw [inst]
      simp only [readTerm, src, term]
      exact .zeta _ _ _
    · read_node 4 at 65 with store, live as src
      read_node 4 at 74 with store, live as dst
      have f := live.column (col := 67) (rhs := c 83) (by decide)
      have a := live.column (col := 68) (rhs := c 56) (by decide)
      have g := live.column (col := 76) (rhs := c 92) (by decide)
      have a' := live.column (col := 77) (rhs := c 56) (by decide)
      have lt := live.child_lt (parent := 101) (child := 104) (lo := 107) (hi := 108)
        (by decide) (by decide) (live.natBound (col := 104) (by decide))
      have step := ih _ (rank ▸ lt)
        (live.request (bus := 255) (message := [c 104, c 83, c 92]) (by decide)) rfl
      simp only [total] at f a g a' step
      rw [f, a] at src
      rw [g, a'] at dst
      simp only [readTerm, src, dst, term]
      exact .app step _
    · have lt1 := live.child_lt (parent := 74) (child := 77) (lo := 92) (hi := 93)
        (by decide) (by decide) (live.natBound (col := 77) (by decide))
      have lt2 := live.child_lt (parent := 74) (child := 80) (lo := 94) (hi := 95)
        (by decide) (by decide) (live.natBound (col := 80) (by decide))
      have first := ih _ (rank ▸ lt1)
        (live.request (bus := 255) (message := [c 77, c 56, c 83]) (by decide)) rfl
      have rest := ih _ (rank ▸ lt2)
        (live.request (bus := 255) (message := [c 80, c 83, c 65]) (by decide)) rfl
      simp only [total] at first rest
      exact .trans first rest

/-- A record whose kind is neither a sort nor a `∀` does not end in a sort. -/
theorem endsInSort_other (names : Names) (d : Decoders) (read : F → VLean.Expr) (id : F)
    (row : Array F) (notSort : cell row 9 ≠ 2) (notPi : cell row 9 ≠ 6) :
    endsInSort (term names _root_.id (construct d read id row)) = false := by
  unfold construct
  split
  case h_3 tag => exact absurd (Fin.ext tag) notSort
  case h_7 tag => exact absurd (Fin.ext tag) notPi
  all_goals simp [term, endsInSort, Core.Primitive.Literal.expr]

/-- A unit NpEndsSort request carries con-leche's test for a telescope
ending in a sort. -/
theorem npEndsSort_of_request (store : Store key params pvs heights traces events d)
    (checked : checkEndsSort key = true) (names : Names) {e res : F}
    (sent : ((262, [e, res]), (1 : F)) ∈ events) :
    res = bit (endsInSort (readTerm names d traces e)) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e res with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 262 ≠ 2) sent
    simp only [endsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      simp only [endsSort, endsPi, endsOther, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · read_node 2 at 56 with store, live as src
      simp [readTerm, src, term, endsInSort, bit]
    · read_node 6 at 65 with store, live as src
      have body := live.column (col := 68) (rhs := c 56) (by decide)
      simp only [total] at body
      rw [body] at src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 262) (message := [c 56, c 74]) (by decide)) rfl
      simpa only [readTerm, total, src, term, endsInSort] using child
    · obtain ⟨row, src, tag, _, _, _⟩ := Apps.expr_at store live (start := 56) (by decide)
      have notSort := excluded_of_live live (start := 56) (flag := 65) (tag := 2)
        (fun z hz => by simp only [endsOther, member, List.mem_append]; exact .inl hz)
      have notPi := excluded_of_live live (start := 56) (flag := 67) (tag := 6)
        (fun z hz => by simp only [endsOther, member, List.mem_append]; exact .inr hz)
      rw [← tag] at notSort notPi
      rw [readTerm, src, endsInSort_other names d _ _ row notSort notPi]
      rfl

end VLean.K.Nested.Normal
