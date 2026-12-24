import Proof.K.Nested.Substitution.Combining

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax
open VLean.K.Nested.Levels (Live.column Live.need)
open LevelNorm (on eq need)
open Judgment.Normal (tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def simpMember (sel out : Nat) (zeros : List Swirl.Expr) (levels : List Nat)
    (requests : List Interaction := []) : Member :=
  ⟨241, true, sel, sel + 286, [c 118, c out], zeros,
    levels.map (levelRecord (c sel)) ++ requests, []⟩

def simpZero := simpMember 31 125 [on 31 (c 119), on 31 (c 126)] [118, 125]
def simpParam := simpMember 32 125 [eq 32 119 (k 1), eq 32 126 (k 1), eq 32 127 (c 120)] [118, 125]
def simpSucc := simpMember 33 125 [eq 33 119 (k 2), eq 33 126 (k 2)] [118, 125]
  [need 33 211 [c 120, c 127]]
def simpMax := simpMember 34 125 [eq 34 119 (k 3)] [118, 125, 132, 139]
  [need 34 211 [c 120, c 132], need 34 211 [c 121, c 139], need 34 210 [c 132, c 139, c 125]]

def simpIMaxZero := simpMember 35 132 [eq 35 119 (k 4), on 35 (c 126)] [118, 125, 132]
  [need 35 211 [c 120, c 125], need 35 211 [c 121, c 132]]
def simpIMaxOne := simpMember 36 132 [eq 36 119 (k 4), eq 36 126 (k 2), on 36 (c 139)]
  [118, 125, 132] [need 36 211 [c 120, c 125], need 36 211 [c 121, c 132],
    need 36 4 [c 127, c 139, c 140, c 141, c 142, c 143, c 144]]

def simpIMaxGate (sel : Nat) : Swirl.Expr := .mul (c sel) (c 150)
def simpIMaxChild (sel : Nat) : Interaction :=
  ⟨4, c 127 :: (List.range' 151 6).map c, simpIMaxGate sel, 1⟩

def simpIMaxNontrivial (sel : Nat) : List Swirl.Expr :=
  clearTest sel (c 126) 146 147 ++ tagTests sel (.add (k (-2)) (c 126)) 148 149 ++
    [eq sel 148 (c 150),
      .mul (simpIMaxGate sel) (c 404),
      .mul (simpIMaxGate sel) (.sub (c 405) (.add (k 1) (.mul (c 157) (k (-1))))),
      on sel (.sub (.mul (c 150) (c 157)) (c 159)), on sel (c 159),
      on sel (.sub (.mul (c 151) (c 157)) (c 404)),
      on sel (.sub (.mul (c 151) (c 158)) (c 405))]

private def simpIMax (sel : Nat) (zeros : List Swirl.Expr) (requests : List Interaction := []) :=
  simpMember sel 132 ([eq sel 119 (k 4)] ++ simpIMaxNontrivial sel ++ zeros)
    [118, 125, 132, 139]
    ([need sel 211 [c 120, c 125], need sel 211 [c 121, c 139], simpIMaxChild sel] ++ requests)

def simpIMaxRightZero := simpIMax 37 [on 37 (c 140), on 37 (c 133)]
def simpIMaxRightSucc := simpIMax 38 [eq 38 140 (k 2)] [need 38 210 [c 125, c 139, c 132]]
def simpIMaxKeep := simpIMax 39
  (clearTest 39 (c 140) 160 161 ++ clearTest 39 (.add (k (-2)) (c 140)) 162 163 ++
    [eq 39 133 (k 4), eq 39 134 (c 125), eq 39 135 (c 139)])

def simpMembers : List Member :=
  [simpZero, simpParam, simpSucc, simpMax, simpIMaxZero, simpIMaxOne,
    simpIMaxRightZero, simpIMaxRightSucc, simpIMaxKeep]

def checkSimp (key : OracleCircuit) : Bool := checkBus key 211 simpMembers

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem child_not_zero {m : Member} {row : Frame}
    (batch : Batch key params pvs heights traces events) (levelStore : K.Levels.checkAir key = true)
    (live : Live events m params row)
    (zeros : ∀ poly ∈ simpIMaxNontrivial m.selector, poly ∈ m.zeros)
    (read : simpIMaxChild m.selector ∈ m.requests)
    (succ : cell row.cur 126 = 2) :
    namedLevel (K.Levels.read traces (cell row.cur 127)) ≠ .zero := by
  have tested := test live (value := .add (k (-2)) (c 126)) (bit := 148) (inverse := 149)
    (fun _ h => zeros _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have bit := Live.column live (col := 148) (rhs := c 150) (zeros _ (by simp [simpIMaxNontrivial]))
  have testedOn : cell row.cur 148 = 1 := by
    simp only [total, shift_of_eq succ, ite_true] at tested
    exact tested
  have gate : cell row.cur 150 = 1 := bit.symm.trans testedOn
  have active : total params row (simpIMaxGate m.selector) = 1 := by
    simp only [simpIMaxGate, total, gate, live.selected, Fin.one_mul]
  have product := live.gated (poly := .sub (.mul (c 150) (c 157)) (c 159))
    (zeros _ (by simp [simpIMaxNontrivial, on]))
  have clear := live.gated (poly := c 159) (zeros _ (by simp [simpIMaxNontrivial, on]))
  have mul := live.gated (poly := .sub (.mul (c 151) (c 158)) (c 405))
    (zeros _ (by simp [simpIMaxNontrivial, on]))
  have inv := live.gatedBy (gate := 150) (poly := .sub (c 405) (.add (k 1) (.mul (c 157) (k (-1)))))
    (zeros _ (by simp [simpIMaxNontrivial, simpIMaxGate])) gate
  simp only [total] at clear inv mul
  simp only [total, gate, Fin.one_mul, clear] at product
  have bitZero : cell row.cur 157 = 0 := eq_of_sub product
  rw [bitZero] at inv
  have nz : cell row.cur 151 ≠ 0 := by
    intro z
    rw [z, Fin.zero_mul] at mul
    have inverseZero : cell row.cur 405 = 0 := (eq_of_sub mul).symm
    rw [inverseZero] at inv
    exact (by decide : (0 : F) - (1 + 0 * -1) ≠ 0) inv
  have child := record batch levelStore (live.request read active)
  exact named_ne_zero child.shape nz

private theorem left_nontrivial {m : Member} {row : Frame}
    (batch : Batch key params pvs heights traces events) (levelStore : K.Levels.checkAir key = true)
    (live : Live events m params row)
    (zeros : ∀ poly ∈ simpIMaxNontrivial m.selector, poly ∈ m.zeros)
    (read : simpIMaxChild m.selector ∈ m.requests)
    (shape : Shape (K.Levels.read traces) (cell row.cur 125) (cell row.cur 126)
      (cell row.cur 127) (cell row.cur 128)) :
    namedLevel (K.Levels.read traces (cell row.cur 125)) ≠ .zero ∧
      namedLevel (K.Levels.read traces (cell row.cur 125)) ≠ .succ .zero := by
  have nz := clear_of_test live (value := c 126) (bit := 146) (inverse := 147)
    (fun _ h => zeros _ (List.mem_append_left _ (List.mem_append_left _ h)))
  refine ⟨named_ne_zero shape nz, ?_⟩
  by_cases tag : cell row.cur 126 = 2
  · have eq := (shape.isSucc tag).2
    rw [eq]
    exact fun h => child_not_zero batch levelStore live zeros read (by exact tag)
      (ConLeche.Level.succ.inj h)
  · exact named_ne_succ shape tag .zero

theorem clSimp_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (comb : checkComb key = true)
    (inventory : checkSimp key = true) : ReadsClSimp traces events := by
  intro l out sent
  change namedLevel (K.Levels.read traces out) = (namedLevel (K.Levels.read traces l)).simplify
  induction rank : l.val using Nat.strong_induction_on generalizing l out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 211 ≠ 2) inventory sent
    simp only [simpMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change [l, out] = [cell row.cur 118, cell row.cur _] at message
       simp only [List.cons.injEq, and_true] at message
       obtain ⟨rfl, rfl⟩ := message
       have src := (live.record batch levelStore (start := 118) (gate := c _)
         (by decide) live.selected).shape)
    · have dst := (live.record batch levelStore (start := 125) (gate := c 31)
        (by decide) live.selected).shape
      rw [src.isZero (live.gated (poly := c 119) (by decide)),
        dst.isZero (live.gated (poly := c 126) (by decide))]
      rfl
    · have dst := (live.record batch levelStore (start := 125) (gate := c 32)
        (by decide) live.selected).shape
      have index := Live.column live (col := 127) (rhs := c 120) (by decide)
      simp only [total] at index
      rw [src.isParam (Live.column live (col := 119) (rhs := k 1) (by decide)),
        dst.isParam (Live.column live (col := 126) (rhs := k 1) (by decide)), index]
      rfl
    · have dst := (live.record batch levelStore (start := 125) (gate := c 33)
        (by decide) live.selected).shape
      obtain ⟨lt, srcEq⟩ := src.isSucc (Live.column live (col := 119) (rhs := k 2) (by decide))
      obtain ⟨_, dstEq⟩ := dst.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 211) (message := [c 120, c 127]) (by decide)) rfl
      rw [srcEq, dstEq]
      exact congrArg ConLeche.Level.succ child
    · obtain ⟨lt, lt', source⟩ := src.isMax (Live.column live (col := 119) (rhs := k 3) (by decide))
      have l := ih _ (rank ▸ lt)
        (Live.need live (bus := 211) (message := [c 120, c 132]) (by decide)) rfl
      have r := ih _ (rank ▸ lt')
        (Live.need live (bus := 211) (message := [c 121, c 139]) (by decide)) rfl
      have out := clComb_of_request batch levelStore comb
        (Live.need live (bus := 210) (message := [c 132, c 139, c 125]) (by decide))
      simp only [total] at l r out
      rw [source, out, l, r]
      rfl
    · obtain ⟨lt, lt', source⟩ := src.isIMax (Live.column live (col := 119) (rhs := k 4) (by decide))
      have l := ih _ (rank ▸ lt)
        (Live.need live (bus := 211) (message := [c 120, c 125]) (by decide)) rfl
      have r := ih _ (rank ▸ lt')
        (Live.need live (bus := 211) (message := [c 121, c 132]) (by decide)) rfl
      have zero := (live.record batch levelStore (start := 125) (gate := c 35)
        (by decide) live.selected).shape.isZero (live.gated (poly := c 126) (by decide))
      simp only [total] at l r
      rw [source]
      change _ = (ConLeche.Level.imax (namedLevel _) (namedLevel _)).simplify
      simp only [ConLeche.Level.simplify, ← l, ← r, zero, namedLevel, CoreSoundness.level]
      simp
    · obtain ⟨lt, lt', source⟩ := src.isIMax (Live.column live (col := 119) (rhs := k 4) (by decide))
      have l := ih _ (rank ▸ lt)
        (Live.need live (bus := 211) (message := [c 120, c 125]) (by decide)) rfl
      have r := ih _ (rank ▸ lt')
        (Live.need live (bus := 211) (message := [c 121, c 132]) (by decide)) rfl
      have succ := (live.record batch levelStore (start := 125) (gate := c 36)
        (by decide) live.selected).shape.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      have child := record batch levelStore
        (Live.need live (bus := 4) (message := [c 127, c 139, c 140, c 141, c 142, c 143, c 144])
          (by decide))
      have zero := child.shape.isZero (live.gated (poly := c 139) (by decide))
      simp only [total] at l r zero
      rw [source]
      change _ = (ConLeche.Level.imax (namedLevel _) (namedLevel _)).simplify
      simp [ConLeche.Level.simplify, ← l, ← r, succ.2, zero, namedLevel, CoreSoundness.level]
    all_goals
      obtain ⟨lt, lt', source⟩ := src.isIMax (Live.column live (col := 119) (rhs := k 4) (by decide))
      have l := ih _ (rank ▸ lt)
        (Live.need live (bus := 211) (message := [c 120, c 125]) (by decide)) rfl
      have r := ih _ (rank ▸ lt')
        (Live.need live (bus := 211) (message := [c 121, c 139]) (by decide)) rfl
      have left := (live.record batch levelStore (start := 125) (gate := c _)
        (by decide) live.selected).shape
      have right := (live.record batch levelStore (start := 139) (gate := c _)
        (by decide) live.selected).shape
      have ⟨nz, no⟩ := left_nontrivial batch levelStore live
        (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) (by decide) left
      simp only [total] at l r
      rw [source]
      change _ = (ConLeche.Level.imax (namedLevel _) (namedLevel _)).simplify
      simp only [ConLeche.Level.simplify, ← l, ← r, nz, no, decide_false, Bool.false_or,
        Bool.false_eq_true, ite_false]
    · have zero := right.isZero (live.gated (poly := c 140) (by decide))
      have out := (live.record batch levelStore (start := 132) (gate := c 37)
        (by decide) live.selected).shape.isZero (live.gated (poly := c 133) (by decide))
      rw [zero, out]
      rfl
    · have succ := (right.isSucc (Live.column live (col := 140) (rhs := k 2) (by decide))).2
      have out := clComb_of_request batch levelStore comb
        (Live.need live (bus := 210) (message := [c 125, c 139, c 132]) (by decide))
      simp only [total] at out
      rw [out, succ]
      rfl
    · have rz := named_ne_zero right (clear_of_test live (value := c 140) (bit := 160) (inverse := 161)
        (fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))))
      have rs := named_ne_succ right (ne_of_shift
        (clear_of_test live (value := .add (k (-2)) (c 140)) (bit := 162) (inverse := 163)
          (fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))))
      have out := (live.record batch levelStore (start := 132) (gate := c 39)
        (by decide) live.selected).shape.isIMax (Live.column live (col := 133) (rhs := k 4) (by decide))
      have x := Live.column live (col := 134) (rhs := c 125) (by decide)
      have y := Live.column live (col := 135) (rhs := c 139) (by decide)
      simp only [total] at x y
      rw [out.2.2, x, y]
      change ConLeche.Level.imax (namedLevel _) (namedLevel _) = _
      generalize namedLevel (K.Levels.read traces (cell row.cur 139)) = z at rz rs ⊢
      cases z <;> simp_all

end VLean.K.Nested.Substitution
