import Proof.K.Arrays.Levels
import Proof.K.Structural
import Spec.Rules.LevelOrder

/-! The seven zero and positivity providers, AIRs 124 through 130. The
recursive requests decrease in level-store index, independently of any
semantic equations between distinct level expressions. -/

set_option autoImplicit false
namespace VLean.K.Levels.Predicates
open Swirl Expressions Structural
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def zeroRule : Rule :=
  ⟨124, 8, [1], [.request 4 (List.range' 1 7) (c 0), equalWhen 0 2 (k 0)]⟩

def succRule : Rule :=
  ⟨127, 15, [8], [.request 4 (List.range' 8 7) (c 0), equalWhen 0 9 (k 2),
    equalWhen 0 10 (c 1)]⟩

def binary (air : Nat) (tag : F) (bus : Nat) (children : List Nat) : Rule :=
  ⟨air, 22, [15], [.request 4 (List.range' 15 7) (c 0), equalWhen 0 16 (k tag),
    equalWhen 0 17 (c 1), equalWhen 0 18 (c 8)] ++
      children.map (fun n => .request bus [n] (c 0))⟩

def zeroRules := [zeroRule, binary 125 3 16 [1,8], binary 126 4 16 [8]]
def posRules := [succRule, binary 128 3 17 [1], binary 129 3 17 [8], binary 130 4 17 [8]]

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 16 zeroRules && checkBus key 17 posRules

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {id : F} {r : Frame}

private theorem of_binary (batch : Batch key params pvs heights traces events)
    (level : checkAir key = true) {air bus : Nat} {tag : F} {children : List Nat}
    (h : Checked events (binary air tag bus children).reqs r)
    (isTag : tag = 3 ∨ tag = 4) :
    let a := cell r.cur
    (a 1).val < (a 15).val ∧ (a 8).val < (a 15).val ∧
    read traces (a 15) = (if tag = 3 then Level.max else Level.imax)
      (read traces (a 1)) (read traces (a 8)) := by
  have sent : ((4, [cell r.cur 15, cell r.cur 16, cell r.cur 17, cell r.cur 18,
      cell r.cur 19, cell r.cur 20, cell r.cur 21]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := List.range' 15 7) (bus := 4) (by simp [binary]) h.live
  have t : cell r.cur 16 = tag :=
    h.equalAt (gate := 0) (rhs := k tag) (by simp [binary]) h.live
  have x : cell r.cur 17 = cell r.cur 1 :=
    h.equalAt (gate := 0) (rhs := c 1) (by simp [binary]) h.live
  have y : cell r.cur 18 = cell r.cur 8 :=
    h.equalAt (gate := 0) (rhs := c 8) (by simp [binary]) h.live
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, eq, den⟩ := (Arrays.levels batch level).lookup batch.decoded batch.stores
    batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at eq
  have kind := eq.1.symm.trans t
  dsimp only
  rw [← x, ← y, eq.2.1, eq.2.2.1]
  cases den.constructor with
  | max _ _ _ l r val => exact ⟨l, r, by rw [ite_eq_left (by grind)]; exact val⟩
  | imax _ _ _ l r val => exact ⟨l, r, by rw [ite_eq_right (by grind)]; exact val⟩
  | _ => grind

theorem zero_of_request (batch : Batch key params pvs heights traces events)
    (level : checkAir key = true) (check : checkInventory key = true)
    (sent : ((16, [id]), (1 : F)) ∈ events) : Core.Zero (read traces id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing id with
  | ind _ ih =>
    obtain ⟨rule, mem, r, h, fields⟩ := receive batch (by decide : 16 ≠ 2)
      (Bool.and_eq_true_iff.mp check).1 sent
    simp only [zeroRules, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · have input := h.requestAt (gate := c 0) (cols := List.range' 1 7) (bus := 4)
        (by simp [zeroRule]) h.live
      have tag : cell r.cur 2 = 0 :=
        h.equalAt (gate := 0) (rhs := k 0) (by simp [zeroRule]) h.live
      have eq : id = cell r.cur 1 := (List.cons.inj fields).1
      obtain ⟨_, balance, ext⟩ := batch.balance
      obtain ⟨row, _, payload, den⟩ := (Arrays.levels batch level).lookup
        (id := cell r.cur 1) (fields := [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5,
          cell r.cur 6, cell r.cur 7]) batch.decoded batch.stores batch.evaluation balance ext input
      have kind := (List.cons.inj payload).1.symm.trans tag
      rw [eq]
      cases den.constructor with
      | zero _ val => rw [val]; exact .lz_zero
      | _ => grind
    · have eq : id = cell r.cur 15 := (List.cons.inj fields).1
      obtain ⟨l, rgt, val⟩ := of_binary batch level h (.inl rfl)
      rw [eq, val, ite_eq_left rfl]
      rw [eq] at rank
      exact .lz_max _ _
        (ih _ (rank ▸ l) (h.requestAt (cols := [1]) (gate := c 0) (by simp [binary]) h.live) rfl)
        (ih _ (rank ▸ rgt) (h.requestAt (cols := [8]) (gate := c 0) (by simp [binary]) h.live) rfl)
    · have eq : id = cell r.cur 15 := (List.cons.inj fields).1
      obtain ⟨_, rgt, val⟩ := of_binary batch level h (.inr rfl)
      rw [eq, val, ite_eq_right (by decide)]
      rw [eq] at rank
      exact .lz_imax _ _
        (ih _ (rank ▸ rgt) (h.requestAt (cols := [8]) (gate := c 0) (by simp [binary]) h.live) rfl)

theorem pos_of_request (batch : Batch key params pvs heights traces events)
    (level : checkAir key = true) (check : checkInventory key = true)
    (sent : ((17, [id]), (1 : F)) ∈ events) : Core.Pos (read traces id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing id with
  | ind _ ih =>
    obtain ⟨rule, mem, r, h, fields⟩ := receive batch (by decide : 17 ≠ 2)
      (Bool.and_eq_true_iff.mp check).2 sent
    simp only [posRules, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have input : ((4, [cell r.cur 8, cell r.cur 9, cell r.cur 10, cell r.cur 11,
          cell r.cur 12, cell r.cur 13, cell r.cur 14]), (1 : F)) ∈ events :=
        h.requestAt (gate := c 0) (cols := List.range' 8 7) (bus := 4) (by simp [succRule]) h.live
      have tag : cell r.cur 9 = 2 :=
        h.equalAt (gate := 0) (rhs := k 2) (by simp [succRule]) h.live
      rw [tag] at input
      have eq : id = cell r.cur 8 := (List.cons.inj fields).1
      rw [eq, Arrays.level_succ batch level input]
      exact .lp_succ _
    · have eq : id = cell r.cur 15 := (List.cons.inj fields).1
      obtain ⟨l, _, val⟩ := of_binary batch level h (.inl rfl)
      rw [eq, val, ite_eq_left rfl]
      rw [eq] at rank
      exact .lp_max_l _ _
        (ih _ (rank ▸ l) (h.requestAt (cols := [1]) (gate := c 0) (by simp [binary]) h.live) rfl)
    · have eq : id = cell r.cur 15 := (List.cons.inj fields).1
      obtain ⟨_, rgt, val⟩ := of_binary batch level h (.inl rfl)
      rw [eq, val, ite_eq_left rfl]
      rw [eq] at rank
      exact .lp_max_r _ _
        (ih _ (rank ▸ rgt) (h.requestAt (cols := [8]) (gate := c 0) (by simp [binary]) h.live) rfl)
    · have eq : id = cell r.cur 15 := (List.cons.inj fields).1
      obtain ⟨_, rgt, val⟩ := of_binary batch level h (.inr rfl)
      rw [eq, val, ite_eq_right (by decide)]
      rw [eq] at rank
      exact .lp_imax _ _
        (ih _ (rank ▸ rgt) (h.requestAt (cols := [8]) (gate := c 0) (by simp [binary]) h.live) rfl)

end VLean.K.Levels.Predicates
