import Proof.K.Expressions
import Proof.K.Judgment.CheckLeaves

/-! Connect the shared expression store to the original typing judgments.
The only remaining leaf observations are about the level store. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores

noncomputable def Decoders.reading (d : Decoders) (traces : List (Option Trace)) : Point.Reading :=
  ⟨readExpr d traces, d.readLevel, d.slot⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem Batch.readsSort (batch : Batch key params pvs heights traces events) (d : Decoders)
    (zero : ∀ {trace j id fields}, ReadAt traces .level trace j id fields →
      cell (frameAt trace #[] j).cur 11 = 1 → (d.readLevel id).isZero = true) :
    Point.ReadsSort (d.reading traces) traces :=
  ⟨fun h tag => batch.read_sort d h tag, zero⟩

theorem Batch.readsLeaves (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (agrees : d.Agrees traces events)
    (succ : ∀ {i x y p zero pos : F}, ((4, [i, 2, x, y, p, zero, pos]), (1 : F)) ∈ events →
      d.readLevel i = .succ (d.readLevel x)) :
    Judgment.ReadsLeaves (d.reading traces) events := by
  refine ⟨fun h => (batch.unit_attributes checked agrees h).1, ?_, ?_, succ⟩
  · intro i x y z l f p a sent
    obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
    have eq := fields_eq found
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨tag, hx, hy, _⟩ := eq
    change readExpr d traces i = .fvar x.val (readExpr d traces y)
    rw [(batch.interpret_row checked agrees found).1]
    simp [construct, ← tag, ← hx, ← hy]
  · intro i x y z l f p a sent
    obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
    have eq := fields_eq found
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨tag, hx, _⟩ := eq
    rw [hx]
    exact batch.read_sort d found tag.symm

end VLean.K.Expressions
