import Proof.NatArithmetic.Solution
import Spec.Core.NaturalExamples
set_option autoImplicit false
namespace VLean.Core.Examples
open Primitive Arithmetic

private def lit0 : Literal := ⟨[],by decide⟩
private def lit1 : Literal := ⟨[1],by decide⟩
private def lit2 : Literal := ⟨[2],by decide⟩

theorem zeroConstructor : Red natConstructorEnv (.natLit 0) (.const 1 []) :=
  .red_nat_zero lit0 1 1 _ rfl rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem packSuccessor : Red natConstructorEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  .red_nat_succ_lit lit2 lit1 lit1 2 1 _ _ (.natLit 1) (by unfold natBounded; decide)
    false (by intro h; cases h) (fun _ => rfl) false (by intro h; cases h) (fun _ => rfl) rfl rfl (by decide)
    (.nat_add_snoc 0 false false .nat_add_nil rfl) rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

private def absent : ReadFlags := ⟨false,false⟩

private theorem skipped (e : Expr) : absent.skips e e e := by
  intro b _; cases b <;> rfl

private theorem noRead {e : Expr} {env : Environment} : absent.steps (Red env) e e e := by
  intro b on; cases b <;> cases on

private def maxDigit : Literal := ⟨[16777215],by decide⟩
private def twoLimbs : Literal := ⟨[0,1],by decide⟩

theorem additionCarries : Red primitiveEnv (app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) :=
  .red_nat_add 3 1 _ _ _ _ _ maxDigit lit1 twoLimbs (by unfold natBounded; decide)
    rfl ⟨by decide,rfl,rfl,rfl⟩ absent absent noRead (skipped _) noRead (skipped _)
    (.nat_add_snoc 1 true false (.nat_add_snoc 0 false true .nat_add_nil rfl) rfl) ⟨rfl,rfl⟩

theorem comparisonFires : Red primitiveEnv (app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  .red_nat_beq_less (env := primitiveEnv) 4 1 _ _ _ _ _ lit1 lit2 rfl ⟨by decide,rfl,rfl,rfl⟩
    absent absent noRead (skipped _) noRead (skipped _) 6 1 _ rfl ⟨by decide,rfl,rfl,rfl⟩
    lit1 (by decide) (.nat_add_snoc 0 false false .nat_add_nil rfl) ⟨rfl,rfl⟩

theorem multiplicationFires : Red arithmeticEnv (app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  .red_nat_mul 8 1 _ _ _ _ _ ⟨[3],by decide⟩ ⟨[5],by decide⟩ ⟨[15],by decide⟩
    (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl⟩ absent absent noRead (skipped _) noRead (skipped _)
    productExample ⟨rfl,rfl⟩

end VLean.Core.Examples
