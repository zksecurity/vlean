import Proof.K.Spine.Rows
import Proof.K.Judgment.Application.Stores

/-! Interpretation of unit requests on the K Spine bus. The recursive request
in an application row is on its function, which is smaller in the decoded
expression. The checked array row supplies the final argument in snoc order. -/

set_option autoImplicit false
namespace VLean.K.Spine
open Swirl Expressions
open Judgment.Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

def ReadsSpine (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e head args : F}, ((15, [e, head, args]), (1 : F)) ∈ events →
    Core.Spine (readExpr d traces e) (readExpr d traces head) (Arrays.readArray d traces args)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

private theorem readHead (store : Store key params pvs heights traces events d)
    (h : Checked events head.reqs r) :
    Core.Spine (readExpr d traces (cell r.cur 8)) (readExpr d traces (cell r.cur 8))
      (Arrays.readArray d traces (cell r.cur 1)) := by
  let a := cell r.cur
  have expr : ((3, [a 8, a 9, a 10, a 11, a 12, a 13, a 14, a 15, a 16]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := List.range' 8 9) (by decide) h.live
  have args : ((5, [a 1, a 2, a 3, a 4, a 5, a 6, a 7]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := List.range' 1 7) (by decide) h.live
  have noApp : a 9 ≠ 4 := by
    intro tag
    have test := h.zeroTestAt (gate := c 0) (value := k (-4) +ₑ c 9) (bit := 17) (inverse := 18)
      (by intro req mem; exact List.mem_append_left _ mem) h.live
    have on : a 17 = 1 := test.1 (by change (-4 : F) + a 9 = 0; rw [tag]; decide)
    have off : a 17 = 0 := h.equalAt (gate := 0) (rhs := k 0) (by decide) h.live
    exact (by decide : (1 : F) ≠ 0) (on.symm.trans off)
  have nilTag : a 2 = 0 := h.equalAt (gate := 0) (rhs := k 0) (by decide) h.live
  have view := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees args).2.2.2
  rcases view with ⟨_, nil⟩ | ⟨snoc, _, _⟩
  · rw [nil]
    exact .spine_head _ (fun _ _ eq => noApp (store.app_fields expr eq).1)
  · exact ((by decide : (0 : F) ≠ 1) (nilTag.symm.trans snoc)).elim

private theorem readApp (store : Store key params pvs heights traces events d)
    (h : Checked events app.reqs r)
    (ih : ∀ {e head args : F},
      sizeOf (readExpr d traces e) < sizeOf (readExpr d traces (cell r.cur 24)) →
      ((15, [e, head, args]), (1 : F)) ∈ events →
      Core.Spine (readExpr d traces e) (readExpr d traces head) (Arrays.readArray d traces args)) :
    Core.Spine (readExpr d traces (cell r.cur 24)) (readExpr d traces (cell r.cur 42))
      (Arrays.readArray d traces (cell r.cur 17)) := by
  let a := cell r.cur
  have expr : ((3, [a 24, a 25, a 26, a 27, a 28, a 29, a 30, a 31, a 32]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := List.range' 24 9) (by decide) h.live
  have args : ((5, [a 17, a 18, a 19, a 20, a 21, a 22, a 23]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := List.range' 17 7) (by decide) h.live
  have tag : a 25 = 4 := h.equalAt (gate := 0) (rhs := k 4) (by decide) h.live
  have fn : a 26 = a 33 := h.equalAt (gate := 0) (rhs := c 33) (by decide) h.live
  have arg : a 27 = a 1 := h.equalAt (gate := 0) (rhs := c 1) (by decide) h.live
  have shape := store.app expr tag
  rw [fn, arg] at shape
  have child : ((15, [a 33, a 42, a 10]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 0) (cols := [33, 42, 10]) (by decide) h.live
  have smaller : sizeOf (readExpr d traces (a 33)) < sizeOf (readExpr d traces (a 24)) := by
    rw [shape]
    simp
    omega
  have prefixSpine := ih smaller child
  have snocTag : a 18 = 1 := h.equalAt (gate := 0) (rhs := k 1) (by decide) h.live
  have prior : a 19 = a 10 := h.equalAt (gate := 0) (rhs := c 10) (by decide) h.live
  have entry : a 20 = a 1 := h.equalAt (gate := 0) (rhs := c 1) (by decide) h.live
  have view := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees args).2.2.2
  rcases view with ⟨nil, _⟩ | ⟨_, _, snoc⟩
  · exact ((by decide : (1 : F) ≠ 0) (snocTag.symm.trans nil)).elim
  · rw [prior, entry] at snoc
    rw [shape, snoc]
    exact .spine_app _ _ _ _ prefixSpine

theorem readsSpine (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) : ReadsSpine d traces events := by
  intro e hd args sent
  induction size : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e hd args with
  | ind _ ih =>
    have below {child head args : F} (smaller : sizeOf (readExpr d traces child) < sizeOf (readExpr d traces e))
        (request : ((15, [child, head, args]), (1 : F)) ∈ events) :
        Core.Spine (readExpr d traces child) (readExpr d traces head) (Arrays.readArray d traces args) :=
      ih _ (size ▸ smaller) request rfl
    obtain ⟨rule, mem, frame, checked, message⟩ := Structural.receive store.batch (by decide) inventory sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · change [e, hd, args] = [cell frame.cur 8, cell frame.cur 8, cell frame.cur 1] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact readHead store checked
    · change [e, hd, args] = [cell frame.cur 24, cell frame.cur 42, cell frame.cur 17] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact readApp store checked below

end VLean.K.Spine
