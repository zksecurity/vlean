import Proof.K.Judgment.Normal.Premises

/-! Interpretation of the two Shape providers of AIR 236. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Core Expressions
open Application (Store)
open LevelNorm (Member on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def shapeConst : Member where
  air := 236
  mult := 69
  selector := 0
  bus := 154
  message := [c 33]
  zeros := [eq 0 43 (k 3), eq 0 44 (c 9), on 0 (c 58),
    on 0 ((k 1 +ₑ c 59 *ₑ k (-1) +ₑ c 61 *ₑ k (-1)) *ₑ c 63 -ₑ c 67),
    on 0 (c 61 *ₑ c 65 -ₑ c 68), on 0 (c 67 +ₑ c 68)] ++
    tagTests 0 (c 57) 59 60 ++ tagTests 0 (k (-15) +ₑ c 57) 61 62 ++
    tagTests 0 (k (-2) +ₑ c 6) 63 64 ++ tagTests 0 (k (-1) +ₑ c 6) 65 66
  reads := [record 0 5 2 7, record 0 3 42 9, need 0 15 [c 33, c 42, c 2],
    need 0 147 [c 9, c 57, c 58]]
  splits := []

def shapeOther : Member where
  air := 236
  mult := 70
  selector := 1
  bus := 154
  message := [c 9]
  zeros := [on 1 (c 37 *ₑ c 39 -ₑ c 41),
    on 1 (c 27 +ₑ c 29 +ₑ c 31 +ₑ c 33 +ₑ c 35 +ₑ c 41 -ₑ k 1)] ++
    tagTests 1 (k (-1) +ₑ c 19) 27 28 ++ tagTests 1 (k (-2) +ₑ c 19) 29 30 ++
    tagTests 1 (k (-6) +ₑ c 19) 31 32 ++ tagTests 1 (k (-9) +ₑ c 19) 33 34 ++
    tagTests 1 (k (-10) +ₑ c 19) 35 36 ++ tagTests 1 (k (-5) +ₑ c 19) 37 38 ++
    tagTests 1 (c 6) 39 40
  reads := [record 1 5 2 7, record 1 3 18 9, need 1 15 [c 9, c 18, c 2]]
  splits := []

def checkShapes (key : OracleCircuit) : Bool := checkBus key 154 [shapeConst, shapeOther]

#guard Generated.candidateCircuit.any checkShapes

/-- Natural operation class and eliminator bit returned for an actual
NatOp record. Only the non-eliminator records are used by Shape. -/
def ReadsNatOp (env : Environment) (d : Decoders) (events : List Event) : Prop :=
  ∀ {i cls : F}, ((147, [i, cls, 0]), (1 : F)) ∈ events →
    env.natOpClass (d.slot i) = cls.val ∧ env.eliminator (d.slot i) = false

def ReadsShape (d : Point.Reading) (env : Environment) (events : List Event) : Prop :=
  ∀ {i : F}, ((154, [i]), (1 : F)) ∈ events → Core.Shape env (d.expr i)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {env : Environment} {r : Frame}

private theorem shape_const_row (h : Active params events shapeConst r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (ops : ReadsNatOp env d events) :
    Core.Shape env (readExpr d traces (cell r.cur 33)) := by
  have spine := h.spine spines (e := 33) (head := 42) (args := 2) (by decide)
  have constant := const_read store (h.expr (start := 42) (by decide))
    (h.column (col := 43) (rhs := k 3) (by decide))
  rw [constant, h.column (col := 44) (rhs := c 9) (by decide)] at spine
  have natOp : ((147, [cell r.cur 9, cell r.cur 57, cell r.cur 58]), (1 : F)) ∈ events :=
    h.request (message := [c 9, c 57, c 58]) (by decide)
  have off : cell r.cur 58 = 0 := h.poly (e := c 58) (by decide)
  rw [off] at natOp
  obtain ⟨classEq, elim⟩ := ops natOp
  obtain ⟨len, _⟩ := h.arrayLength store (start := 2) (by decide)
  have classZero := h.test (value := c 57) (bit := 59) (inverse := 60)
    (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ mem))))
  have succ := h.tag (col := 57) (tag := 15) (bit := 61) (inverse := 62)
    (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ mem)))
  have two := h.tag (col := 6) (tag := 2) (bit := 63) (inverse := 64)
    (by intro e mem; exact List.mem_append_left _ (List.mem_append_right _ mem))
  have one := h.tag (col := 6) (tag := 1) (bit := 65) (inverse := 66)
    (by intro e mem; exact List.mem_append_right _ mem)
  have binary : cell r.cur 67 = (1 + cell r.cur 59 * (-1) + cell r.cur 61 * (-1)) * cell r.cur 63 := by
    have z := h.poly (e := (k 1 +ₑ c 59 *ₑ k (-1) +ₑ c 61 *ₑ k (-1)) *ₑ c 63 -ₑ c 67)
      (by decide)
    simp only [total] at z
    grind
  have unary : cell r.cur 68 = cell r.cur 61 * cell r.cur 65 := by
    have z := h.poly (e := c 61 *ₑ c 65 -ₑ c 68) (by decide)
    simp only [total] at z
    grind
  have forbidden := h.poly (e := c 67 +ₑ c 68) (by decide)
  simp only [total] at forbidden
  refine .shape_const _ _ _ _ spine elim ?_ ?_
  · intro nonzero nonSucc lengthTwo
    have clsOff : cell r.cur 59 = 0 := by
      have ne : total params r (c 57) ≠ 0 := fun same => nonzero (classEq.trans (congrArg Fin.val same))
      simpa only [ite_eq_right ne] using classZero
    have succOff := succ.2 (fun same => nonSucc (classEq.trans (congrArg Fin.val same)))
    have twoOn := two.1 (Fin.ext (len.symm.trans lengthTwo))
    rw [clsOff, succOff, twoOn] at binary
    rw [succOff] at unary
    rw [binary, unary] at forbidden
    exact (by decide : (1 : F) ≠ 0) (by simpa only [Fin.zero_mul, Fin.add_zero, Fin.zero_add, Fin.one_mul] using forbidden)
  · intro isSucc lengthOne
    have succOn := succ.1 (Fin.ext (classEq.symm.trans isSucc))
    have tag : cell r.cur 6 = 1 := Fin.ext (len.symm.trans lengthOne)
    have oneOn := one.1 tag
    have twoOff := two.2 (tag ▸ (by decide : (1 : F) ≠ 2))
    rw [twoOff] at binary
    rw [succOn, oneOn] at unary
    rw [binary, unary, Fin.mul_zero] at forbidden
    exact (by decide : (1 : F) ≠ 0) (by simpa only [Fin.zero_mul, Fin.add_zero, Fin.zero_add, Fin.one_mul] using forbidden)

private theorem shape_other_row (h : Active params events shapeOther r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) :
    Core.Shape env (readExpr d traces (cell r.cur 9)) := by
  have spine := h.spine spines (e := 9) (head := 18) (args := 2) (by decide)
  obtain ⟨len, _⟩ := h.arrayLength store (start := 2) (by decide)
  refine .shape_other _ _ _ spine ?_
  obtain ⟨row, same, kind, x, y⟩ := store.read_ctor (h.expr (start := 18) (by decide)).fields
  rw [same]
  have allowed : cell r.cur 19 = 1 ∨ cell r.cur 19 = 2 ∨ cell r.cur 19 = 6 ∨
      cell r.cur 19 = 9 ∨ cell r.cur 19 = 10 ∨ (cell r.cur 19 = 5 ∧ cell r.cur 6 = 0) := by
    by_contra rejected
    push Not at rejected
    obtain ⟨noFvar, noSort, noPi, noNat, noStr, notBare⟩ := rejected
    have fvar := h.tag (col := 19) (tag := 1) (bit := 27) (inverse := 28)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))))))
    have sort := h.tag (col := 19) (tag := 2) (bit := 29) (inverse := 30)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))))))
    have pi := h.tag (col := 19) (tag := 6) (bit := 31) (inverse := 32)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))))
    have nat := h.tag (col := 19) (tag := 9) (bit := 33) (inverse := 34)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))))
    have str := h.tag (col := 19) (tag := 10) (bit := 35) (inverse := 36)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    have lam := h.tag (col := 19) (tag := 5) (bit := 37) (inverse := 38)
      (by intro e mem; exact List.mem_append_left _ (List.mem_append_right _ mem))
    have bare := h.test (value := c 6) (bit := 39) (inverse := 40)
      (by intro e mem; exact List.mem_append_right _ mem)
    have lambda : cell r.cur 41 = cell r.cur 37 * cell r.cur 39 := by
      have z := h.poly (e := c 37 *ₑ c 39 -ₑ c 41) (by decide)
      simp only [total] at z
      grind
    have sum := h.poly (e := c 27 +ₑ c 29 +ₑ c 31 +ₑ c 33 +ₑ c 35 +ₑ c 41 -ₑ k 1) (by decide)
    simp only [total] at sum
    have lambdaOff : cell r.cur 41 = 0 := by
      by_cases isLam : cell r.cur 19 = 5
      · have nz : total params r (c 6) ≠ 0 := notBare isLam
        have bareOff : cell r.cur 39 = 0 := by simpa only [ite_eq_right nz] using bare
        rw [lambda, bareOff, Fin.mul_zero]
      · rw [lambda, lam.2 isLam, Fin.zero_mul]
    rw [fvar.2 noFvar, sort.2 noSort, pi.2 noPi, nat.2 noNat, str.2 noStr, lambdaOff] at sum
    exact (by decide : (0 : F) - 1 ≠ 0) sum
  simp only [show 18 + 1 = 19 by decide] at kind
  rcases allowed with tag | tag | tag | tag | tag | ⟨tag, empty⟩
  all_goals simp [construct, kind, tag, Core.otherHead, Primitive.Literal.expr]
  apply List.length_eq_zero_iff.mp
  rw [len, empty]
  rfl

theorem readsShape (store : Store key params pvs heights traces events d)
    (inventory : checkShapes key = true)
    (spines : Spine.ReadsSpine d traces events) (ops : ReadsNatOp env d events) :
    ReadsShape (d.reading traces) env events := by
  intro i sent
  obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch inventory (by decide) sent
  rcases List.mem_cons.mp hm with rfl | last
  · have eq : cell r.cur 33 = i := List.head_eq_of_cons_eq payload
    exact eq ▸ shape_const_row h store spines ops
  · obtain rfl := List.mem_singleton.mp last
    have eq : cell r.cur 9 = i := List.head_eq_of_cons_eq payload
    exact eq ▸ shape_other_row h store spines

end VLean.K.Judgment.Normal
