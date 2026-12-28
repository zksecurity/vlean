import Proof.K.Arrays.Levels
import Proof.K.Structural
import Spec.Rules.LevelOrder

/-! AIRs 131 and 132 compare two arrays in order. The prefix request
uses a smaller array identifier, so no rank hypothesis is needed. -/

set_option autoImplicit false
namespace VLean.K.Arrays.Equality
open Swirl Core Expressions Structural
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def record (start : Nat) : Requirement := .request 6 (List.range' start 6) (c 0)

def empty : Rule :=
  ⟨131, 18, [1,7,13], [record 1, record 7, equalWhen 0 2 (k 0), equalWhen 0 8 (k 0)]⟩

def diff : Swirl.Expr := .add (c 20) (.mul (c 33) (k (-1)))

def snoc : Rule :=
  ⟨132, 57, [27,40,46],
    [record 27, record 40, equalWhen 0 28 (k 1), equalWhen 0 29 (c 8), equalWhen 0 30 (c 20),
      equalWhen 0 41 (k 1), equalWhen 0 42 (c 14), equalWhen 0 43 (c 33),
      .request 23 [8,14,51] (c 0), .request 142 [20,1] (c 56), .request 142 [33,1] (c 56),
      .zero (.sub (.mul (c 0) (.add (k 1) (.mul (c 54) (k (-1))))) (c 56))] ++
    zeroTest (c 0) diff 54 55⟩

def checkInventory (key : OracleCircuit) := checkBus key 23 [empty, snoc]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {reqs : List Requirement} {r : Frame}

theorem nilArray (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true)
    (h : Checked events reqs r) {i : Nat} (member : record i ∈ reqs)
    (tag : equalWhen 0 (i+1) (k 0) ∈ reqs) :
    Kind.level.read traces (cell r.cur i) = [] := by
  have sent := h.requestAt (bus := 6) (cols := List.range' i 6) (gate := c 0) member h.live
  have value : cell r.cur (i+1) = 0 := h.equalAt tag h.live
  rcases (view (b := .level) batch inv (by exact sent)
    (id := cell r.cur i) (snoc := cell r.cur (i+1)) (prior := cell r.cur (i+2))
    (entry := cell r.cur (i+3)) (len := cell r.cur (i+4)) (tail := [cell r.cur (i+5)])).cases with
    off | on
  · exact off.2
  · exact False.elim ((by decide : (0 : F) ≠ 1) (value.symm.trans on.1))

theorem snocArray (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true)
    (h : Checked events reqs r) {i p e : Nat} (member : record i ∈ reqs)
    (tag : equalWhen 0 (i+1) (k 1) ∈ reqs)
    (prior : equalWhen 0 (i+2) (c p) ∈ reqs)
    (entry : equalWhen 0 (i+3) (c e) ∈ reqs) :
    (cell r.cur p).val < (cell r.cur i).val ∧
    Kind.level.read traces (cell r.cur i) =
      Kind.level.read traces (cell r.cur p) ++ [cell r.cur e] := by
  have sent := h.requestAt (bus := 6) (cols := List.range' i 6) (gate := c 0) member h.live
  have value : cell r.cur (i+1) = 1 := h.equalAt tag h.live
  have hp : cell r.cur (i+2) = cell r.cur p := h.equalAt prior h.live
  have he : cell r.cur (i+3) = cell r.cur e := h.equalAt entry h.live
  rcases (view (b := .level) batch inv (by exact sent)
    (id := cell r.cur i) (snoc := cell r.cur (i+1)) (prior := cell r.cur (i+2))
    (entry := cell r.cur (i+3)) (len := cell r.cur (i+4)) (tail := [cell r.cur (i+5)])).cases with
    off | on
  · exact False.elim ((by decide : (0 : F) ≠ 1) (off.1.symm.trans value))
  · rw [← hp, ← he]
    exact on.2

theorem eq_of_request (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true) (check : checkInventory key = true)
    (read : F → Level)
    (norm : ∀ {i j : F}, ((142, [i,j]), (1 : F)) ∈ events → LNorm (read i) (read j))
    {x y rank : F} (sent : ((23, [x,y,rank]), (1 : F)) ∈ events) :
    LevelEqArray ((Kind.level.read traces x).map read) ((Kind.level.read traces y).map read) := by
  induction n : x.val using Nat.strong_induction_on generalizing x y rank with
  | ind _ ih =>
    obtain ⟨rule, mem, row, h, msg⟩ := Structural.receive batch (by decide : 23 ≠ 2) check sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [empty, List.map_cons, List.map_nil, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      rw [nilArray batch inv h (i := 1) (by decide) (by decide),
        nilArray batch inv h (i := 7) (by decide) (by decide)]
      exact .lvleqa_nil
    · simp only [snoc, List.map_cons, List.map_nil, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      obtain ⟨lt, left⟩ := snocArray batch inv h (i := 27) (p := 8) (e := 20)
        (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_, right⟩ := snocArray batch inv h (i := 40) (p := 14) (e := 33)
        (by decide) (by decide) (by decide) (by decide)
      have child := h.requestAt (bus := 23) (cols := [8,14,51]) (gate := c 0) (by decide) h.live
      have tail := ih _ (n ▸ lt) (x := cell row.cur 8) (y := cell row.cur 14)
        (rank := cell row.cur 51) child rfl
      rw [left, right, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
      refine .lvleqa_snoc _ _ _ _ (read (cell row.cur 1)) tail ?_
      by_cases same : cell row.cur 20 = cell row.cur 33
      · exact .inl (congrArg read same)
      have ne : total #[] row diff ≠ 0 := by simp only [total, diff]; grind
      have flag := (h.zeroTestAt (gate := c 0) (value := diff) (bit := 54) (inverse := 55)
        (by decide) h.live).2 ne
      have gate := h.zero (.sub (.mul (c 0) (.add (k 1) (.mul (c 54) (k (-1))))) (c 56))
        (by decide) #[]
      simp only [total, h.live, flag] at gate
      have on : cell row.cur 56 = 1 := by grind
      exact .inr ⟨norm (h.requestAt (bus := 142) (cols := [20,1]) (gate := c 56) (by decide) on),
        norm (h.requestAt (bus := 142) (cols := [33,1]) (gate := c 56) (by decide) on)⟩

#guard Generated.candidateCircuit.any checkInventory
end VLean.K.Arrays.Equality
