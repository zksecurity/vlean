import Proof.K.Family.Constructors.Rows
import Proof.K.Judgment.Binders.Stores
import Proof.K.Judgment.Normal.Premises
import Spec.Rules.InductiveStructural

/-! The three binder helpers of a recursor equation, all in AIR 218:
`CloseLam` (bus 63) abstracts a list of locals into lambdas, `LocalsAfter`
(64) orders the locals by depth, and `LamTail` (106) removes leading
lambdas. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core
open LevelNorm (Member on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `close-lam-nil`. -/
def closeNil : Member where
  air := 218
  selector := 2
  mult := 105
  bus := 63
  message := [c 16, c 25, c 16]
  zeros := [on 2 (c 26), on 2 (c 21)]
  reads := [node 2 16 17, list 2 25 26]
  splits := []

/-- `close-lam-snoc`. The last local 85 has depth 41 and type 16. -/
def closeSnoc : Member where
  air := 218
  selector := 3
  mult := 106
  bus := 63
  message := [c 44, c 94, c 60]
  zeros := [eq 3 95 (k 1), eq 3 96 (c 69), eq 3 97 (c 85), eq 3 86 (k 1), eq 3 87 (c 41), eq 3 88 (c 16),
    on 3 (c 54), eq 3 26 (k 1), eq 3 27 (c 53), eq 3 28 (c 85), eq 3 77 (k 5), eq 3 78 (c 16),
    eq 3 79 (c 32), on 3 (c 49), on 3 (c 65)]
  reads := [node 3 16 17, list 3 25 26, node 3 32 33, node 3 44 45, list 3 53 54, node 3 60 61, list 3 69 70,
    node 3 76 77, node 3 85 86, list 3 94 95, need 3 11 [c 44, c 25, c 41, k 0, c 32],
    need 3 63 [c 76, c 69, c 60]]
  splits := [natural 3 41, ⟨c 3, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩]

/-- `locals-after-nil`. -/
def localsNil : Member where
  air := 218
  selector := 4
  mult := 107
  bus := 64
  message := [c 19, c 16]
  zeros := [on 4 (c 20)]
  reads := [list 4 19 20]
  splits := [natural 4 16]

/-- `locals-after-snoc`. -/
def localsSnoc : Member where
  air := 218
  selector := 5
  mult := 108
  bus := 64
  message := [c 35, c 16]
  zeros := [eq 5 36 (k 1), eq 5 37 (c 19), eq 5 38 (c 26), eq 5 27 (k 1)]
  reads := [list 5 19 20, node 5 26 27, list 5 35 36, need 5 64 [c 19, c 16]]
  splits := [natural 5 16, ⟨c 5, c 25 *ₑ k (-1) +ₑ c 28, 42, 43⟩, ⟨c 5, c 16 *ₑ k (-1) +ₑ c 28, 44, 45⟩]

/-- `lam-tail-nil`. -/
def tailNil : Member where
  air := 218
  selector := 14
  mult := 117
  bus := 106
  message := [c 16, k 0, c 16]
  zeros := []
  reads := [node 14 16 17]
  splits := []

/-- `lam-tail-step`. -/
def tailStep : Member where
  air := 218
  selector := 15
  mult := 118
  bus := 106
  message := [c 28, c 25, c 37]
  zeros := [eq 15 29 (k 5), eq 15 31 (c 16)]
  reads := [node 15 16 17, node 15 28 29, node 15 37 38, need 15 106 [c 16, k (-1) +ₑ c 25, c 37]]
  splits := [natural 15 25, ⟨c 15, k (-1) +ₑ c 25, 46, 47⟩]

def closeMembers : List Member := [closeNil, closeSnoc]
def localsMembers : List Member := [localsNil, localsSnoc]
def tailMembers : List Member := [tailNil, tailStep]

def checkOpening (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 63 closeMembers && Judgment.Normal.checkBus key 64 localsMembers &&
    Judgment.Normal.checkBus key 106 tailMembers

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

theorem val_le {x y : F} (small : x.val < 2 ^ 28) (gap : (x * -1 + y).val < 2 ^ 28) : x.val ≤ y.val := by
  have sum : x + (x * -1 + y) = y := by grind
  rw [← sum, Judgment.Normal.add_val small gap]
  exact Nat.le_add_right _ _

theorem node_fvar (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 1) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .fvar (cell r.cur (start+1)).val (readExpr d traces (cell r.cur (start+2))) := by
  obtain ⟨row, same, ht, hx, hy, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 1 := live.column (rhs := k 1) tag
  simpa [construct, ht, hx, hy, kind] using same

theorem closeLam_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOpening key = true) (abs : Judgment.Binders.ReadsAbs d traces events)
    {e xs out : F} (sent : ((63, [e, xs, out]), (1 : F)) ∈ events) :
    CloseLam Abs (readExpr d traces e) (Arrays.readArray d traces xs) (readExpr d traces out) := by
  induction rank : xs.val using Nat.strong_induction_on generalizing e xs out with
  | ind _ ih =>
    simp only [checkOpening, Bool.and_eq_true] at checked
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked.1.1 (by decide : 63 ≠ 2) sent
    simp only [closeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [closeNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      rw [list_nil store live (id := 25) (start := 26) (by decide) (by decide)]
      have lbr := (node_attributes store live (id := 16) (start := 17) (by decide)).1
      rw [show cell r.cur (17 + 4) = 0 from live.poly (e := c 21) (by decide)] at lbr
      exact .close_lam_nil _ lbr
    · simp only [closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have grown := list_snoc store live (id := 94) (start := 95) (by decide) (by decide)
      rw [show cell r.cur (95 + 1) = cell r.cur 69 from live.column (rhs := c 69) (by decide),
        show cell r.cur (95 + 2) = cell r.cur 85 from live.column (rhs := c 85) (by decide)] at grown
      have single := (list_snoc store live (id := 25) (start := 26) (by decide) (by decide)).2
      rw [show cell r.cur (26 + 1) = cell r.cur 53 from live.column (rhs := c 53) (by decide),
        show cell r.cur (26 + 2) = cell r.cur 85 from live.column (rhs := c 85) (by decide),
        list_nil store live (id := 53) (start := 54) (by decide) (by decide), List.nil_append] at single
      have local_ := node_fvar store live (id := 85) (start := 86) (by decide) (by decide)
      rw [show cell r.cur (86 + 1) = cell r.cur 41 from live.column (rhs := c 41) (by decide),
        show cell r.cur (86 + 2) = cell r.cur 16 from live.column (rhs := c 16) (by decide)] at local_
      have lam := node_lam store live (id := 76) (start := 77) (by decide) (by decide)
      rw [show cell r.cur (77 + 1) = cell r.cur 16 from live.column (rhs := c 16) (by decide),
        show cell r.cur (77 + 2) = cell r.cur 32 from live.column (rhs := c 32) (by decide)] at lam
      have abstracted := abs (live.request (bus := 11) (message := [c 44, c 25, c 41, k 0, c 32])
        (by decide))
      simp only [total] at abstracted
      rw [single, local_] at abstracted
      have prior := ih _ (rank ▸ grown.1)
        (live.request (bus := 63) (message := [c 76, c 69, c 60]) (by decide)) rfl
      simp only [total] at prior
      rw [lam] at prior
      have fvb := node_attributes store live (id := 32) (start := 33) (by decide)
      have fvbBound := (Arrays.entry_bounds store.batch store.expressions (fields_of_live live
        (show node closeSnoc.selector 32 33 ∈ closeSnoc.reads by decide))).2
      have src := (node_attributes store live (id := 44) (start := 45) (by decide)).1
      have dst := (node_attributes store live (id := 60) (start := 61) (by decide)).1
      rw [show cell r.cur (45 + 4) = 0 from live.poly (e := c 49) (by decide)] at src
      rw [show cell r.cur (61 + 4) = 0 from live.poly (e := c 65) (by decide)] at dst
      rw [grown.2, local_]
      refine .close_lam_snoc _ _ _ _ _ _ ?_ abstracted prior src dst
      rw [fvb.2.1]
      exact val_le fvbBound
        (live.bound (s := ⟨c 3, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩) (by decide) live.live)

theorem localsAfter_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOpening key = true) {xs depth : F} (sent : ((64, [xs, depth]), (1 : F)) ∈ events) :
    LocalsAfter (Arrays.readArray d traces xs) depth.val := by
  induction rank : xs.val using Nat.strong_induction_on generalizing xs with
  | ind _ ih =>
    simp only [checkOpening, Bool.and_eq_true] at checked
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked.1.2 (by decide : 64 ≠ 2) sent
    simp only [localsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [localsNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      rw [list_nil store live (id := 19) (start := 20) (by decide) (by decide)]
      exact .locals_after_nil _
    · simp only [localsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have grown := list_snoc store live (id := 35) (start := 36) (by decide) (by decide)
      rw [show cell r.cur (36 + 1) = cell r.cur 19 from live.column (rhs := c 19) (by decide),
        show cell r.cur (36 + 2) = cell r.cur 26 from live.column (rhs := c 26) (by decide)] at grown
      have local_ := node_fvar store live (id := 26) (start := 27) (by decide) (by decide)
      have prior := ih _ (rank ▸ grown.1) (live.request (bus := 64) (message := [c 19, c 16]) (by decide)) rfl
      rw [grown.2, local_]
      refine .locals_after_snoc _ _ _ _ ?_ ?_ prior
      · have bounds := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
          (fields_of_live live
            (show list localsSnoc.selector 19 20 ∈ localsSnoc.reads by decide))).2.2.1
        rw [arrayFvb, bounds.fvb_eq]
        exact val_le bounds.fvb_lt
          (live.bound (s := ⟨c 5, c 25 *ₑ k (-1) +ₑ c 28, 42, 43⟩) (by decide) live.live)
      · exact val_le (live.natBound (col := 16) (by decide))
          (live.bound (s := ⟨c 5, c 16 *ₑ k (-1) +ₑ c 28, 44, 45⟩) (by decide) live.live)

theorem lamTail_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOpening key = true) {ty n tail : F} (sent : ((106, [ty, n, tail]), (1 : F)) ∈ events) :
    LamTail (readExpr d traces ty) n.val (readExpr d traces tail) := by
  induction size : n.val using Nat.strong_induction_on generalizing ty n with
  | ind _ ih =>
    simp only [checkOpening, Bool.and_eq_true] at checked
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked.2 (by decide : 106 ≠ 2) sent
    simp only [tailMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [tailNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      subst size
      exact .lam_tail_nil _
    · simp only [tailStep, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have lam := node_lam store live (id := 28) (start := 29) (by decide) (by decide)
      rw [show cell r.cur (29 + 2) = cell r.cur 16 from live.column (rhs := c 16) (by decide)] at lam
      have gap : (-1 + cell r.cur 25).val < 2 ^ 28 :=
        live.bound (s := ⟨c 15, k (-1) +ₑ c 25, 46, 47⟩) (by decide) live.live
      have next : (cell r.cur 25).val = (-1 + cell r.cur 25).val + 1 := by
        have grown := succ_val gap
        rwa [show 1 + (-1 + cell r.cur 25) = cell r.cur 25 by grind] at grown
      have prior := ih (-1 + cell r.cur 25).val (by omega)
        (live.request (bus := 106) (message := [c 16, k (-1) +ₑ c 25, c 37]) (by decide)) rfl
      rw [← size, lam, next]
      exact .lam_tail_step _ _ _ _ prior

end VLean.K.Family.Constructors
