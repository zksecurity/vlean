import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Arithmetic.Results
import Proof.CoreSoundness.WitnessData.Natural
set_option autoImplicit false
namespace VLean.Core.Examples
open Primitive Arithmetic

private def lit0 : Literal := ⟨[],by decide⟩
private def lit1 : Literal := ⟨[1],by decide⟩
private def lit2 : Literal := ⟨[2],by decide⟩

theorem zeroConstructor : Core.BaseView.Red natConstructorEnv (.natLit 0) (.const 1 []) :=
  .red_nat_zero lit0 1 1 _ rfl rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem packSuccessor : Core.BaseView.Red natConstructorEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  .red_nat_succ_lit lit2 lit1 lit1 2 1 _ _ (.natLit 1) (by unfold natBounded; decide)
    false (by intro h; cases h) (fun _ => rfl) false (by intro h; cases h) (fun _ => rfl) rfl rfl (by decide)
    (.nat_add_snoc 0 false false .nat_add_nil rfl) rfl ⟨by decide,rfl,rfl,rfl⟩ trivial ⟨rfl,rfl⟩

private def absent : ReadFlags := ⟨false,false⟩

private theorem skipped (e : Expr) : absent.skips e e e := by
  intro b _; cases b <;> rfl

private theorem noRead {e : Expr} {env : Environment} {pack : Prop} : absent.steps (Core.Induction.Red env pack) e e e := by
  intro b on; cases b <;> cases on

private def maxDigit : Literal := ⟨[16777215],by decide⟩
private def twoLimbs : Literal := ⟨[0,1],by decide⟩

theorem additionCarries : Core.BaseView.Red primitiveEnv (app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) :=
  .red_nat_add 3 1 _ _ _ _ _ maxDigit lit1 twoLimbs (by unfold natBounded; decide)
    rfl ⟨by decide,rfl,rfl,rfl⟩ absent absent noRead (skipped _) noRead (skipped _)
    (.nat_add_snoc 1 true false (.nat_add_snoc 0 false true .nat_add_nil rfl) rfl) ⟨rfl,rfl⟩

theorem comparisonFires : Core.BaseView.Red primitiveEnv (app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  .red_nat_beq_less (env := primitiveEnv) 4 1 _ _ _ _ _ lit1 lit2 rfl ⟨by decide,rfl,rfl,rfl⟩
    absent absent noRead (skipped _) noRead (skipped _) 6 1 _ rfl ⟨by decide,rfl,rfl,rfl⟩
    lit1 (by decide) (.nat_add_snoc 0 false false .nat_add_nil rfl) ⟨rfl,rfl⟩

theorem multiplicationFires {pack : Prop} : Core.Induction.Red arithmeticEnv pack (app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  .red_nat_mul 8 1 _ _ _ _ _ ⟨[3],by decide⟩ ⟨[5],by decide⟩ ⟨[15],by decide⟩
    (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl⟩ absent absent noRead (skipped _) noRead (skipped _)
    productExample ⟨rfl,rfl⟩

theorem squareTwo {pack : Prop} : Core.Induction.Red arithmeticEnv pack (app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) := by
  have one : NatProduct [1] [1] [1] := .nat_product_small (by decide) (by decide) (by decide)
    ⟨1,0,1,0,0,0,0,by decide⟩
  have twice : NatProduct [1] [2] [2] := .nat_product_small (by decide) (by decide) (by decide)
    ⟨1,0,2,0,0,0,0,by decide⟩
  have sq : NatProduct [2] [2] [4] := .nat_product_small (by decide) (by decide) (by decide)
    ⟨2,0,2,0,0,0,0,by decide⟩
  have first : NatPower [2] 1 0 [2] :=
    .nat_power_odd 1 0 0 0 false [1] [1] [2] (by unfold PowerStep; decide) (.nat_power_zero _ rfl rfl) one twice
  exact .red_nat_pow 9 1 _ _ _ _ _ lit2 lit2 ⟨[4],by decide⟩ (by unfold natBounded; decide)
    rfl ⟨rfl,rfl,rfl⟩ absent absent noRead (skipped _) noRead (skipped _)
    (by decide) (by decide) (by unfold PowerSize; decide)
    (.nat_power_even 2 0 1 0 false [2] [4] (by unfold PowerStep; decide) first sq) ⟨rfl,rfl⟩

theorem fallbackStep : Core.BaseView.Red fallbackEnv (app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
    (.app (.app fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) :=
  .red_delta_nat_left 3 1 _ (primitiveType 3) _ _ _ true (by decide) (by decide)
    ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) false (by simp) (fun _ => rfl)
    (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))) ⟨rfl,rfl⟩

end VLean.Core.Examples
