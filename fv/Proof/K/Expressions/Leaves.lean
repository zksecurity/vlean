import Proof.K.Expressions.Read
import Proof.K.Expressions.Shape

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

theorem CheckedRow.bvar_attributes {events : List Event} {r : Frame}
    (h : CheckedRow events 0 r) :
    Attributes (.bvar (cell r.cur 10).val) (cell r.cur 13) (cell r.cur 14) (cell r.cur 15) := by
  have on := h.gate0.1 h.kind0
  have xBound := h.splitAt (gate := c 25) (value := c 10) (lo := 26) (hi := 27) (by decide) on
  have lbr := h.equalAt (col := 13) (rhs := k 1 +ₑ c 10) (by decide) on
  have fvb := h.equalAt (col := 14) (rhs := k 0) (by decide) on
  have lpb := h.equalAt (col := 15) (rhs := k 0) (by decide) on
  refine ⟨?_, ?_, ?_, h.attributesBound.2.2⟩
  · rw [lbr]
    exact (valAddOne xBound).symm
  · rw [fvb]; rfl
  · rw [lpb]; rfl

theorem Batch.sort_attributes {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {r : Frame} (batch : Batch key params pvs heights traces events) {d : Decoders}
    (agrees : d.Agrees traces events) (h : CheckedRow events 1 r) (kind : cell r.cur 9 = 2) :
    Attributes (.sort (d.readLevel (cell r.cur 10))) (cell r.cur 13) (cell r.cur 14) (cell r.cur 15) := by
  let a := cell r.cur
  have on := h.gate2.1 kind
  have sent : ((4, a 10 :: [a 26, a 27, a 28, a 29, a 30, a 31]), (1 : F)) ∈ events :=
    h.requestAt (gate := c 25) (cols := [10, 26, 27, 28, 29, 30, 31]) (by decide) on
  obtain ⟨s, trace, j, bus, found⟩ := batch.lookup (.inr rfl) sent
  cases s with
  | expr _ | exprArray | levelArray | slot => simp [Store.bus] at bus
  | level =>
    have lbr := h.equalAt (col := 13) (rhs := k 0) (by decide) on
    have fvb := h.equalAt (col := 14) (rhs := k 0) (by decide) on
    have lpb := h.equalAt (col := 15) (rhs := c 29) (by decide) on
    exact ⟨by rw [lbr]; rfl, by rw [fvb]; rfl,
      (agrees.level _ _ _ _ _ _ _ _ _ found).trans (congrArg Fin.val lpb).symm,
      h.attributesBound.2.2⟩

theorem CheckedRow.nat_attributes {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) (kind : cell r.cur 9 = 9) (n : Nat) :
    Attributes (.natLit n) (cell r.cur 13) (cell r.cur 14) (cell r.cur 15) := by
  have on := h.gate9.1 kind
  have lbr := h.equalAt (col := 13) (rhs := k 0) (by decide) on
  have fvb := h.equalAt (col := 14) (rhs := k 0) (by decide) on
  have lpb := h.equalAt (col := 15) (rhs := k 0) (by decide) on
  exact ⟨by rw [lbr]; rfl, by rw [fvb]; rfl, by rw [lpb]; rfl, h.attributesBound.2.2⟩

theorem CheckedRow.string_attributes {events : List Event} {r : Frame}
    (h : CheckedRow events 1 r) (kind : cell r.cur 9 = 10) (s : String) :
    Attributes (.strLit s) (cell r.cur 13) (cell r.cur 14) (cell r.cur 15) := by
  have on := h.gate10.1 kind
  have lbr := h.equalAt (col := 13) (rhs := k 0) (by decide) on
  have fvb := h.equalAt (col := 14) (rhs := k 0) (by decide) on
  have lpb := h.equalAt (col := 15) (rhs := k 0) (by decide) on
  exact ⟨by rw [lbr]; rfl, by rw [fvb]; rfl, by rw [lpb]; rfl, h.attributesBound.2.2⟩

theorem CheckedRow.const_attributes {events : List Event} {traces : List (Option Trace)}
    {r : Frame} {d : Decoders} (agrees : d.Agrees traces events)
    (h : CheckedRow events 2 r) (kind : cell r.cur 9 = 3) :
    Attributes (.const (d.slot (cell r.cur 10)) (d.readLevels (cell r.cur 11)))
      (cell r.cur 13) (cell r.cur 14) (cell r.cur 15) := by
  have on := h.gate3.1 kind
  have sent := h.requestAt (gate := c 62) (bus := 6) (cols := [11, 86, 87, 88, 89, 90])
    (by decide) on
  have lbr := h.equalAt (col := 13) (rhs := k 0) (by decide) on
  have fvb := h.equalAt (col := 14) (rhs := k 0) (by decide) on
  have lpb := h.equalAt (col := 15) (rhs := c 90) (by decide) on
  exact ⟨by rw [lbr]; rfl, by rw [fvb]; rfl,
    (agrees.levels _ _ _ _ _ _ sent).trans (congrArg Fin.val lpb).symm, h.attributesBound.2.2⟩

end VLean.K.Expressions
