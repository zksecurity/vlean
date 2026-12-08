import Spec.Rules.Families.NestedPublicWalkedGenerator
import Proof.Families.NestedWalkedGenerator
import Proof.Families.NestedPublicGeneratorBridge
import Proof.Families.NestedLiteralRules

/-!
# The public walked generator is the proof-side one

The Spec functions `pubCtorWith`, `pubCtorsWith` and `pubGenWithData` are, definitionally, the
proof-side `NestedWalkedGenerator` functions of the same names (the Spec `pubMajors` and
`pubFormerTy` are the proof-side ones, as `pubGen_eq` records). Every readback and renaming theorem
of `NestedWalkedGenerator` and `NestedWalkedGeneratorRename` therefore applies to the Spec
generator input unchanged.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche

theorem pubCtorWith_eq (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) (tyN : ConLeche.Expr) :
    pubCtorWith p rd M c ctor tyN =
      VLean.FamilySoundness.NestedWalkedGenerator.pubCtorWith p rd M c ctor tyN := rfl

theorem pubCtorsWith_eq (p : BlockShape) (rd : ClassRead) (Ms : List TargetMajor)
    (data : List (List ConLeche.Expr)) :
    pubCtorsWith p rd Ms data =
      VLean.FamilySoundness.NestedWalkedGenerator.pubCtorsWith p rd Ms data := rfl

theorem pubGenWithData_eq (fe : FEnv) (p : BlockShape) (params : List ConLeche.Expr) (rd : ClassRead)
    (data : List (List ConLeche.Expr)) :
    pubGenWithData fe p params rd data =
      VLean.FamilySoundness.NestedWalkedGenerator.pubGenWithData fe p params rd data := rfl

/-- The earlier public generator input is the case of the declared specialization as the walked
datum. -/
theorem pubCtor_eq_with (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) :
    pubCtor p rd M c ctor =
      (instPisWith M.ds (targetCtorAt M ctor.1)).bind fun tyD => pubCtorWith p rd M c ctor tyD :=
  VLean.FamilySoundness.NestedWalkedGenerator.pubCtor_eq_with p rd M c ctor

end VLean.Core.Families.Nested.PublicCheck
