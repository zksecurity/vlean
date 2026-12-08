/- Literal rows for the admitted gcd and bitwise records. -/
import Proof.TermAdmission.NatWitnessXorAssembly

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatRecursiveWitnesses
open Core Core.Admission Core.Primitive Core.Arithmetic
open Core.Recursive (baseFull)
open Core.Families (Context)
open NatWitnessFixPrefix (gcdPrior gcdContext gcdName gcdCovered reachesGcd gcdWorkerContext
  landPrior landContext landName landCovered reachesLand bitContext
  lorPrior lorContext lorName lorCovered reachesLor)
open NatWitnessXorAssembly (xorPrior xorContext xorName xorCovered reachesXor bneContext)
open NaturalLiteral (oneLiteral zeroLiteral boundedOne)

private def reads : ReadFlags := ⟨false,false⟩
private theorem steps (G : Context) :
    reads.steps (Core.Red G.1 G.2) oneLiteral.expr oneLiteral.expr oneLiteral.expr := by
  intro b yes; cases b <;> contradiction
private theorem skips : reads.skips oneLiteral.expr oneLiteral.expr oneLiteral.expr := by
  intro b _; cases b <;> rfl

private theorem logicOne (kind : Nat) (k : kind < 3) (neq : kind ≠ 2) :
    NatLogic oneLiteral.digits oneLiteral.digits oneLiteral.digits kind 1 :=
  .nat_logic_step 0 k (.nat_logic_nil k) (fun _ => by decide) (fun _ => by decide) (fun h => (neq h).elim)
private theorem xorOne : NatLogic oneLiteral.digits oneLiteral.digits zeroLiteral.digits 2 1 :=
  .nat_logic_step 0 (by decide) (.nat_logic_nil (by decide)) (by decide) (by decide) (fun _ => by decide)

private theorem landRed :
    Core.Red landContext.1 landContext.2 (app₂ 253 (.natLit 1) (.natLit 1)) (.natLit 1) :=
  baseFull (.red_nat_land 253 0 (NatWitnessLogic.logic false).type
    oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral oneLiteral oneLiteral
    boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _) skips (steps _) skips
    (logicOne 0 (by decide) (by decide)) ⟨rfl,rfl⟩)

private theorem lorRed :
    Core.Red lorContext.1 lorContext.2 (app₂ 254 (.natLit 1) (.natLit 1)) (.natLit 1) :=
  baseFull (.red_nat_lor 254 0 (NatWitnessLogic.logic true).type
    oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral oneLiteral oneLiteral
    boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _) skips (steps _) skips
    (logicOne 1 (by decide) (by decide)) ⟨rfl,rfl⟩)

private theorem xorRed :
    Core.Red xorContext.1 xorContext.2 (app₂ 266 (.natLit 1) (.natLit 1)) (.natLit 0) :=
  baseFull (.red_nat_xor 266 0 NatWitnessBEqOps.xorPoint.type
    oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral oneLiteral zeroLiteral
    (by unfold natBounded; decide) rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _) skips (steps _) skips
    xorOne ⟨rfl,rfl⟩)

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance

theorem gcdWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natGcdName ∧
      canonical h.declarations p.index = some ConLeche.natGcdName ∧
      Γ.1.natOpClass p.index = 6 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) :=
  ⟨_,⟨gcdPrior,reachesGcd⟩,NatWitnessGcd.point,.head _,rfl,gcdName,rfl,gcdCovered,by decide,(NatWitnessGcd.reduces gcdWorkerContext)⟩

theorem landWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natLandName ∧
      canonical h.declarations p.index = some ConLeche.natLandName ∧
      Γ.1.natOpClass p.index = 10 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) :=
  ⟨_,⟨landPrior,reachesLand⟩,(NatWitnessLogic.logic false),.head _,rfl,landName,rfl,landCovered,by decide,landRed⟩

theorem lorWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natLorName ∧
      canonical h.declarations p.index = some ConLeche.natLorName ∧
      Γ.1.natOpClass p.index = 11 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) :=
  ⟨_,⟨lorPrior,reachesLor⟩,(NatWitnessLogic.logic true),.head _,rfl,lorName,rfl,lorCovered,by decide,lorRed⟩

theorem xorWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natXorName ∧
      canonical h.declarations p.index = some ConLeche.natXorName ∧
      Γ.1.natOpClass p.index = 12 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 0) :=
  ⟨_,⟨xorPrior,reachesXor⟩,NatWitnessBEqOps.xorPoint,.head _,rfl,xorName,rfl,xorCovered,by decide,xorRed⟩

end VLean.TermAdmission.NatRecursiveWitnesses
