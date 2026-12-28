import Proof.K.Nested.Tables.Reads

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request Active)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Occur (kind_of_live)
open scoped Occur

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- A unit NpRes request resolves every constant, projection owner and
literal of its expression in the view at the requested level. -/
theorem npRes_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (names : Names)
    (constants : names.constant = indexNames.constant)
    {b first level e : F} {source : Core.Environment} {view : ConLeche.Env}
    (reads : ResolveReads events d b first source view level.val)
    (sent : ((399, [b, first, level, e]), (1 : F)) ∈ events) :
    ResolvesAt source view (readTerm names d traces e) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch (checkedBus checked (bus := 399) (rows := resMembers)
        (by simp [buses])) (by decide) sent
    simp only [resMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · read_node 2 at 52 with store, live as src
      simp only [readTerm, src, term]
      exact .sort _
    · read_node 0 at 52 with store, live as src
      simp only [readTerm, src, term]
      exact .bvar _
    · read_node 3 at 55 with store, live as src
      have diff := live.bound (s := ⟨c 36, c 67 +ₑ c 70 *ₑ k (-1), 82, 83⟩) (by decide) live.live
      have le := le28 (live.natBound (col := 70) (by decide)) diff (right := cell r.cur 67)
        (by simp only [total]; grind)
      obtain ⟨ci, stored⟩ := reads.viewAny
        (live.request (bus := 240) (message := [c 48, c 64, c 70, c 57, c 45, c 73]) (by decide)) le
      simp only [readTerm, src, term, constants]
      exact .const _ _ ci stored
    · read_node 4 at 47 with store, live as src
      rw [show cell r.cur 49 = cell r.cur 22 from live.column (col := 49) (rhs := c 22) (by decide),
        show cell r.cur 50 = cell r.cur 31 from live.column (col := 50) (rhs := c 31) (by decide)] at src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 399) (message := [c 40, c 56, c 59, c 22]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 399) (message := [c 40, c 56, c 59, c 31]) (by decide)) rfl
      simp only [readTerm, src, term]
      exact .app x y
    · read_node 6 at 47 with store, live as src
      rw [show cell r.cur 49 = cell r.cur 22 from live.column (col := 49) (rhs := c 22) (by decide),
        show cell r.cur 50 = cell r.cur 31 from live.column (col := 50) (rhs := c 31) (by decide)] at src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 399) (message := [c 40, c 56, c 59, c 22]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 399) (message := [c 40, c 56, c 59, c 31]) (by decide)) rfl
      simp only [readTerm, src, term]
      exact .pi x y
    · read_node 5 at 70 with store, live as src
      rw [show cell r.cur 72 = cell r.cur 45 from live.column (col := 72) (rhs := c 45) (by decide),
        show cell r.cur 73 = cell r.cur 54 from live.column (col := 73) (rhs := c 54) (by decide)] at src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 399) (message := [c 63, c 79, c 82, c 45]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 399) (message := [c 63, c 79, c 82, c 54]) (by decide)) rfl
      simp only [readTerm, src, term]
      exact .lam x y
    · read_node 7 at 61 with store, live as src
      rw [show cell r.cur 63 = cell r.cur 76 from live.column (col := 63) (rhs := c 76) (by decide),
        show cell r.cur 64 = cell r.cur 85 from live.column (col := 64) (rhs := c 85) (by decide),
        show cell r.cur 65 = cell r.cur 45 from live.column (col := 65) (rhs := c 45) (by decide)] at src
      have t := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 399) (message := [c 54, c 70, c 73, c 76]) (by decide)) rfl
      have v := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 399) (message := [c 54, c 70, c 73, c 85]) (by decide)) rfl
      have b := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 399) (message := [c 54, c 70, c 73, c 45]) (by decide)) rfl
      simp only [readTerm, src, term]
      exact .letE t v b
    · read_node 8 at 55 with store, live as src
      rw [show cell r.cur 59 = cell r.cur 82 from live.column (col := 59) (rhs := c 82) (by decide)] at src
      have diff := live.bound (s := ⟨c 39, c 67 +ₑ c 70 *ₑ k (-1), 91, 92⟩) (by decide) live.live
      have le := le28 (live.natBound (col := 70) (by decide)) diff (right := cell r.cur 67)
        (by simp only [total]; grind)
      obtain ⟨ci, stored⟩ := reads.viewAny
        (live.request (bus := 240) (message := [c 48, c 64, c 70, c 57, c 45, c 73]) (by decide)) le
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 399) (message := [c 48, c 64, c 67, c 82]) (by decide)) rfl
      simp only [readTerm, src, term, constants]
      exact .proj _ _ _ ci stored x
    · read_node 9 at 52 with store, live as src
      obtain ⟨ty, rank, address, stored, support⟩ := reads.natSlot
        (live.request (bus := 248) (message := [c 45, c 61, k 0, c 67]) (by decide))
      simp only [readTerm, src, term]
      exact .nat _ _ rank ty address stored support
    · read_node 10 at 52 with store, live as src
      obtain ⟨ty, rank, address, stored, support⟩ := reads.stringSlot
        (live.request (bus := 248) (message := [c 45, c 61, k 1, c 67]) (by decide))
      simp only [readTerm, src, term]
      exact .string _ _ rank ty address stored support

end VLean.K.Nested.Tables
