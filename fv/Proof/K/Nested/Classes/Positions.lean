import Proof.K.Nested.Classes.Rows

/-! The motive positions of a prefix layout (`NpMotPos`, bus 351) and the search in them
(`NpFindN`, bus 337), con-leche's `List.findIdx?` over natural numbers stored as bound
variables. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- The number stored by an entry of a position array. -/
def positionCode : VLean.Expr → Nat
  | .bvar i => i
  | _ => 0

noncomputable def positions (d : Decoders) (traces : List (Option Trace)) (xs : F) : List Nat :=
  (Arrays.readArray d traces xs).map positionCode

/-- What a unit NpFindN request says: `idx` is the position of the first entry from `j` on
which is `v`, or the length of the array when there is none. -/
def FindMeaning (ps : List Nat) (v j idx : Nat) : Prop :=
  j ≤ idx ∧ idx ≤ ps.length ∧
    (ps.drop j).findIdx? (· == v) = if idx = ps.length then none else some (idx - j)

theorem npFindN_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true) {xs v j idx : F}
    (sent : ((337, [xs, v, j, idx]), (1 : F)) ∈ events) :
    FindMeaning (positions d traces xs) v.val j.val idx.val := by
  induction rank : (positions d traces xs).length - j.val using Nat.strong_induction_on
      generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 337) (rows := [findnMissEnd, findnHit, findnStep]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · have len := (Occur.array_length store live (start := 71) (by decide)).1
      rw [show cell r.cur (71 + 4) = cell r.cur 65 from
        live.column (col := 75) (rhs := c 65) (by decide)] at len
      have size : (positions d traces (cell r.cur 71)).length = (cell r.cur 65).val := by
        simp [positions, len]
      exact ⟨Nat.le_refl _, size.ge, by simp [size.symm]⟩
    · have found := get_row store get (live.request (bus := 8) (message := [c 80, c 65, c 71]) (by decide))
      simp only [total] at found
      rw [bvar_row store live (start := 71) (by decide) (by decide),
        show cell r.cur (71 + 2) = cell r.cur 68 from
          live.column (col := 73) (rhs := c 68) (by decide)] at found
      have hit : (positions d traces (cell r.cur 80))[(cell r.cur 65).val]? =
          some (cell r.cur 68).val := by simp [positions, found, positionCode]
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp hit
      refine ⟨Nat.le_refl _, Nat.le_of_lt inside, ?_⟩
      rw [List.drop_eq_getElem_cons inside, entry, ite_eq_right (Nat.ne_of_lt inside)]
      simp [List.findIdx?_cons]
    · have found := get_row store get (live.request (bus := 8) (message := [c 45, c 30, c 36]) (by decide))
      simp only [total] at found
      rw [bvar_row store live (start := 36) (by decide) (by decide)] at found
      have hit : (positions d traces (cell r.cur 45))[(cell r.cur 30).val]? =
          some (cell r.cur 38).val := by simp [positions, found, positionCode]
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp hit
      have differ : (cell r.cur 38).val ≠ (cell r.cur 33).val := by
        intro same
        apply nonzero_row live (value := (c 33 *ₑ k (-1)) +ₑ c 38) (flag := 52) (inverse := 53)
          (by decide) (by decide)
        simp only [total, Fin.ext same]
        grind
      have next := valAddOne (live.natBound (col := 30) (by decide))
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 337)
        (message := [c 45, c 33, k 1 +ₑ c 30, c 27]) (by decide)) rfl
      simp only [total, next] at rest
      obtain ⟨low, high, rest⟩ := rest
      refine ⟨by omega, high, ?_⟩
      rw [List.drop_eq_getElem_cons inside, entry, List.findIdx?_cons, rest]
      simp only [beq_eq_false_iff_ne.mpr differ, Bool.false_eq_true, ite_false]
      split
      · rfl
      · simp only [Option.map_some, Option.some.injEq]
        omega

/-- The motives' positions in a prefix layout, as `classRead` lists them. -/
def motivePositions (slots : List ConLeche.ClassSlot) (n : Nat) : List Nat :=
  (List.range n).filter fun s => match slots[s]? with | some (.motive _) => true | _ => false

variable {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat}

/-- A unit NpMotPos request lists the motives among the first `s` slots of the layout. -/
theorem motive_array (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (reads : HeaderReads events d traces b first p w rows slotClass) {s mp : F}
    (sent : ((351, [b, first, s, mp]), (1 : F)) ∈ events) :
    Arrays.readArray d traces mp = (motivePositions w.read.slots s.val).map VLean.Expr.bvar := by
  induction rank : s.val using Nat.strong_induction_on generalizing s mp with
  | ind _ ih =>
    subst rank
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 351) (rows := [motposNil, motposMotive, motposMinor])
        (by simp [buses])) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · simp [nil_row store live (start := 75) (by decide) (by decide), motivePositions]
    · have next := valAddOne (live.natBound (col := 156) (by decide))
      have before := ih _ (by simp only [total, next]; omega) (live.request (bus := 351)
        (message := [c 65, c 106, c 156, c 139]) (by decide)) rfl
      have entry := reads.slots (live.request (bus := 230)
        (message := [c 65, c 106, c 156, k 1, c 109, c 133, c 99, c 72, c 75, c 153]) (by decide))
      simp only [total] at before entry
      rcases entry with ⟨_, _, slot⟩ | ⟨off, _⟩
      · have grown := snoc_row store live (start := 146) (prior := 139) (entry := 159)
          (by decide) (by decide) (by decide) (by decide)
        rw [bvar_row store live (start := 159) (by decide) (by decide),
          show cell r.cur (159 + 2) = cell r.cur 156 from
            live.column (col := 161) (rhs := c 156) (by decide)] at grown
        rw [grown, before, next]
        simp [motivePositions, List.range_succ, slot]
      · exact ((by decide : (1 : F) ≠ 0) off).elim
    · have next := valAddOne (live.natBound (col := 111) (by decide))
      have before := ih _ (by simp only [total, next]; omega) (live.request (bus := 351)
        (message := [c 27, c 68, c 111, c 101]) (by decide)) rfl
      have entry := reads.slots (live.request (bus := 230)
        (message := [c 27, c 68, c 111, k 0, c 71, c 95, c 61, c 34, c 37, c 108]) (by decide))
      simp only [total] at before entry
      rcases entry with ⟨off, _⟩ | ⟨_, ihs, _, slot⟩
      · exact ((by decide : (0 : F) ≠ 1) off).elim
      · rw [before, next]
        simp [motivePositions, List.range_succ, slot]

theorem npMotPos_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (reads : HeaderReads events d traces b first p w rows slotClass) {s mp : F}
    (sent : ((351, [b, first, s, mp]), (1 : F)) ∈ events) :
    positions d traces mp = motivePositions w.read.slots s.val := by
  rw [positions, motive_array store checked reads sent, List.map_map]
  exact List.map_id _

end VLean.K.Nested.Classes
