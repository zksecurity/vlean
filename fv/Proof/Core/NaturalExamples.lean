import Spec.Core.Examples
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

end VLean.Core.Examples
