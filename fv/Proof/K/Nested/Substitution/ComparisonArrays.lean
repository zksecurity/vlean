import Proof.K.Nested.Substitution.Comparison

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax
open VLean.K.Nested.Levels (Live.arrayView Live.need Live.column)
open LevelNorm (on eq need array)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

def eqBothEnd : Member :=
  ⟨241, true, 72, 358, [c 121, c 127, c 118, k 2], [],
    [array 72 121, array 72 127],
    [⟨c 72, c 118 +ₑ c 125 *ₑ k (-1), 133, 134⟩,
      ⟨c 72, c 118 +ₑ c 131 *ₑ k (-1), 135, 136⟩]⟩

def eqOneEnd : Member :=
  ⟨241, true, 73, 359, [c 124, c 130, c 118, k 1],
    [on 73 (c 121 *ₑ (k (-1) +ₑ c 121)), eq 73 121 (c 137),
      on 73 (.sub (k 1 +ₑ c 121 *ₑ k (-1)) (c 136))],
    [array 73 124, array 73 130],
    [⟨c 73, c 118, 119, 120⟩,
      ⟨c 73 *ₑ c 136, c 118 +ₑ c 128 *ₑ k (-1), 138, 139⟩,
      ⟨c 73 *ₑ c 136, k (-1) +ₑ c 118 *ₑ k (-1) +ₑ c 134, 140, 141⟩,
      ⟨c 73 *ₑ c 137, k (-1) +ₑ c 118 *ₑ k (-1) +ₑ c 128, 142, 143⟩,
      ⟨c 73 *ₑ c 137, c 118 +ₑ c 134 *ₑ k (-1), 144, 145⟩]⟩

def eqStep (sel : Nat) (pass : Bool) : Member :=
  ⟨241, true, sel, 286 + sel, [c 138, c 144, c 132, c 135],
    if pass then [] else [on sel (c 135 *ₑ (k (-1) +ₑ c 135))],
    [array sel 138, array sel 144, need sel 9 [c 138, c 132, c 118],
      need sel 9 [c 144, c 132, c 125], need sel 214 [c 118, c 125, if pass then k 2 else c 135]] ++
      (if pass then [need sel 215 [c 138, c 144, k 1 +ₑ c 132, c 135]] else []),
    [⟨c sel, c 132, 133, 134⟩]⟩

def checkEquivList (key : OracleCircuit) : Bool :=
  checkBus key 215 [eqBothEnd, eqOneEnd, eqStep 74 true, eqStep 75 false]

noncomputable def tailLevels (traces : List (Option Trace)) (us : F) (j : Nat) : List ConLeche.Level :=
  ((Arrays.readLevels traces us).drop j).map namedLevel

private theorem tail_nil {traces : List (Option Trace)} {us : F} {j : Nat}
    (h : (Arrays.readLevels traces us).length ≤ j) : tailLevels traces us j = [] := by
  simp [tailLevels, List.drop_eq_nil_of_le h]

private theorem tail_cons {traces : List (Option Trace)} {us : F} {j : Nat} {u : VLean.Level}
    (h : (Arrays.readLevels traces us)[j]? = some u) :
    tailLevels traces us j = namedLevel u :: tailLevels traces us (j+1) := by
  obtain ⟨lt, elem⟩ := List.getElem?_eq_some_iff.mp h
  simp only [tailLevels]
  nth_rw 1 [List.drop_eq_getElem_cons lt]
  rw [elem, List.map_cons]

private theorem flag_of_boolean {x : F} (h : x * (-1 + x) = 0) : x = 0 ∨ x = 1 :=
  (one_of_two h).imp id eq_of_shift

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem clEqL_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (neq : Levels.checkClNeq key = true)
    (top : checkLeqTop key = true) (equiv : checkEquiv key = true)
    (inventory : checkEquivList key = true)
    (simpReads : ReadsClSimp traces events) (leqReads : ReadsClLeq traces events)
    {us vs j res : F} (sent : ((215, [us, vs, j, res]), (1 : F)) ∈ events) :
    levelResultCode (ConLeche.Level.isEquivList (tailLevels traces us j.val)
      (tailLevels traces vs j.val)) = res := by
  induction rank : (Arrays.readLevels traces us).length - j.val using Nat.strong_induction_on
    generalizing us vs j res with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 215 ≠ 2) inventory sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · change [us, vs, j, res] = [cell row.cur 121, cell row.cur 127, cell row.cur 118, (2 : F)]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have u := Live.arrayView live batch arrays (start := 121) (by decide)
      have v := Live.arrayView live batch arrays (start := 127) (by decide)
      have du := live.bound (value := c 118 +ₑ c 125 *ₑ k (-1))
        (lo := 133) (hi := 134) List.mem_cons_self
      have dv := live.bound (value := c 118 +ₑ c 131 *ₑ k (-1))
        (lo := 135) (hi := 136) (List.mem_cons_of_mem _ List.mem_cons_self)
      have lu := le28 (right := cell row.cur 118) u.bound du (by simp only [total]; grind)
      have lv := le28 (right := cell row.cur 118) v.bound dv (by simp only [total]; grind)
      rw [tail_nil (by simpa only [Arrays.readLevels, List.length_map, u.length] using lu),
        tail_nil (by simpa only [Arrays.readLevels, List.length_map, v.length] using lv)]
      rfl
    · change [us, vs, j, res] = [cell row.cur 124, cell row.cur 130, cell row.cur 118, (1 : F)]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have u := Live.arrayView live batch arrays (start := 124) (by decide)
      have v := Live.arrayView live batch arrays (start := 130) (by decide)
      have uLen : (Arrays.readLevels traces (cell row.cur 124)).length = (cell row.cur 128).val := by
        simpa only [Arrays.readLevels, List.length_map] using u.length
      have vLen : (Arrays.readLevels traces (cell row.cur 130)).length = (cell row.cur 134).val := by
        simpa only [Arrays.readLevels, List.length_map] using v.length
      have idx := live.bound (value := c 118) (lo := 119) (hi := 120) List.mem_cons_self
      have flag := live.gated (poly := c 121 *ₑ (k (-1) +ₑ c 121)) (by decide)
      change cell row.cur 121 * (-1 + cell row.cur 121) = 0 at flag
      change (cell row.cur 118).val < 2 ^ 28 at idx
      have selected : cell row.cur 73 = 1 := live.selected
      rcases flag_of_boolean flag with left | right
      · have gate := eq_of_sub (live.gated (poly := .sub (k 1 +ₑ c 121 *ₑ k (-1)) (c 136)) (by decide))
        have on : cell row.cur 136 = 1 := by simp only [total, left] at gate; grind
        have active : total params row (c 73 *ₑ c 136) = 1 := by
          simp only [total, on, selected, Fin.one_mul]
        have du := live.split ⟨c 73 *ₑ c 136, c 118 +ₑ c 128 *ₑ k (-1), 138, 139⟩
          (List.mem_cons_of_mem _ List.mem_cons_self) active
        have dv := live.split ⟨c 73 *ₑ c 136, k (-1) +ₑ c 118 *ₑ k (-1) +ₑ c 134, 140, 141⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) active
        have lu := le28 (right := cell row.cur 118) u.bound du (by simp only [total]; grind)
        have lv := (Range.lt28 idx v.bound dv (by simp only [total]; grind)).1
        have hu : (Arrays.readLevels traces (cell row.cur 124)).length ≤ (cell row.cur 118).val := uLen ▸ lu
        have hv : (cell row.cur 118).val < (Arrays.readLevels traces (cell row.cur 130)).length := vLen ▸ lv
        rw [tail_nil hu, tail_cons (List.getElem?_eq_getElem hv)]
        rfl
      · have gate := Live.column live (col := 121) (rhs := c 137) (by decide)
        have on : cell row.cur 137 = 1 := gate.symm.trans right
        have active : total params row (c 73 *ₑ c 137) = 1 := by
          simp only [total, on, selected, Fin.one_mul]
        have du := live.split ⟨c 73 *ₑ c 137, k (-1) +ₑ c 118 *ₑ k (-1) +ₑ c 128, 142, 143⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) active
        have dv := live.split ⟨c 73 *ₑ c 137, c 118 +ₑ c 134 *ₑ k (-1), 144, 145⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))) active
        have lu := (Range.lt28 idx u.bound du (by simp only [total]; grind)).1
        have lv := le28 (right := cell row.cur 118) v.bound dv (by simp only [total]; grind)
        have hu : (cell row.cur 118).val < (Arrays.readLevels traces (cell row.cur 124)).length := uLen ▸ lu
        have hv : (Arrays.readLevels traces (cell row.cur 130)).length ≤ (cell row.cur 118).val := vLen ▸ lv
        rw [tail_nil hv, tail_cons (List.getElem?_eq_getElem hu)]
        rfl
    · change [us, vs, j, res] = [cell row.cur 138, cell row.cur 144, cell row.cur 132, cell row.cur 135]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have u := CoreSoundness.lookupLevel (Arrays.lget batch arrays get
        (Live.need live (bus := 9) (message := [c 138, c 132, c 118]) (by decide)))
      have v := CoreSoundness.lookupLevel (Arrays.lget batch arrays get
        (Live.need live (bus := 9) (message := [c 144, c 132, c 125]) (by decide)))
      have head := code_eq_two (clEq_of_request batch levelStore neq top equiv simpReads leqReads
        (Live.need live (bus := 214) (message := [c 118, c 125, k 2]) (by decide)))
      have idx := live.bound (value := c 132) (lo := 133) (hi := 134) List.mem_cons_self
      have succ := valAddOne idx
      simp only [total] at succ
      simp only [total] at u v head
      have lt := (List.getElem?_eq_some_iff.mp u).1
      have smaller : (Arrays.readLevels traces (cell row.cur 138)).length - (1 + cell row.cur 132).val <
          (Arrays.readLevels traces (cell row.cur 138)).length - (cell row.cur 132).val := by
        rw [succ]
        omega
      have tail := ih _ (rank ▸ smaller)
        (Live.need live (bus := 215) (message := [c 138, c 144, k 1 +ₑ c 132, c 135]) (by decide)) rfl
      simp only [total, succ] at tail
      rw [tail_cons u, tail_cons v, ConLeche.Level.isEquivList, head]
      exact tail
    · change [us, vs, j, res] = [cell row.cur 138, cell row.cur 144, cell row.cur 132, cell row.cur 135]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have u := CoreSoundness.lookupLevel (Arrays.lget batch arrays get
        (Live.need live (bus := 9) (message := [c 138, c 132, c 118]) (by decide)))
      have v := CoreSoundness.lookupLevel (Arrays.lget batch arrays get
        (Live.need live (bus := 9) (message := [c 144, c 132, c 125]) (by decide)))
      have head := clEq_of_request batch levelStore neq top equiv simpReads leqReads
        (Live.need live (bus := 214) (message := [c 118, c 125, c 135]) (by decide))
      have flag := live.gated (poly := c 135 *ₑ (k (-1) +ₑ c 135)) (by decide)
      simp only [total] at u v head
      rw [tail_cons u, tail_cons v, ConLeche.Level.isEquivList]
      cases h : (namedLevel (K.Levels.read traces (cell row.cur 118))).isEquiv
          (namedLevel (K.Levels.read traces (cell row.cur 125))) with
      | none => simpa [h] using head
      | some b =>
        cases b
        · simpa [h] using head
        · have two : cell row.cur 135 = 2 := by simpa [h, levelResultCode] using head.symm
          simp only [total, two] at flag
          exact (by decide : (2 : F) * (-1 + 2) ≠ 0) flag |>.elim

end VLean.K.Nested.Substitution
