/- A literal arithmetic row with no reductions of its arguments. The
protected Nat.add point supplies the binary operation class and type. -/
import Proof.TermAdmission.NatAddWitnessAdd

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddPoint
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (oneLiteral twoLiteral boundedTwo)

private theorem addTwo : Sum oneLiteral oneLiteral twoLiteral :=
  .nat_add_snoc 0 false false .nat_add_nil (by decide)

theorem reducesOneOne (G : Context) :
    let H := publishPoint G addPoint
    Core.Red H.1 H.2 (app₂ 16 (.natLit 1) (.natLit 1)) (.natLit 2) := by
  intro H
  let absent : ReadFlags := ⟨false,false⟩
  have ty : H.1.constType 16 0 addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have none : absent.steps (Core.Red H.1 H.2) (.natLit 1) oneLiteral.expr (.natLit 1) := by
    intro bit hit
    cases bit <;> contradiction
  have same : absent.skips (.natLit 1) oneLiteral.expr (.natLit 1) := by
    intro bit _
    cases bit <;> rfl
  exact baseFull (.red_nat_add 16 0 addType (.natLit 1) (.natLit 1) (.natLit 1) (.natLit 1)
    oneLiteral oneLiteral twoLiteral boundedTwo rfl ty absent absent none same none same
    addTwo ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatAddPoint
