/- The closed Nat.shiftLeft install on top of the structural arithmetic
basis. The checker verifies the exact exported definition and both
certificate proof terms of the compatible con-leche pin variant. -/
import Proof.TermAdmission.StructuralPreludeRecords
import ConLeche.Kernel.NatOpPins

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftLeftPrelude
open ConLeche ConLeche.Model

/-- The shift certificate prefix immediately follows the structural one. -/
def declarations : List Declaration :=
  let input := ArithmeticCertificateData.declarations.toList.drop StructuralPrelude.declarations.length
  input.take (input.findIdx (fun d => d.names.contains natShiftLeftName) + 1)

private def run : CheckM Env := declarations.foldlM
  (checkDecl .verified (pureOps .verified) [natOpPinSet_v1]) StructuralPrelude.environment

open Lean in
elab "shiftLeftEnvironment%" : term => do
  let .ok E := run | throwError "the pure checker rejects the Nat.shiftLeft extension"
  return Lean.toExpr E

set_option maxRecDepth 100000 in
def environment : Env := shiftLeftEnvironment%

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000 in
set_option cbv.maxSteps 200000000 in
set_option maxHeartbeats 8000000 in
private theorem accepted : run = .ok environment := by cbv

theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V environment, LfpCover m [] :=
  (foldS (indTier (V := V)) declarations StructuralPrelude.environment (StructuralPrelude.invariant V) accepted).model

private theorem copied : StructuralPrelude.environment.consts.all (fun ci =>
    environment.find? ci.name == some ci &&
    environment.findTable? ci.name == StructuralPrelude.environment.findTable? ci.name) = true := by decide

theorem keepsStructural : Keeps StructuralPrelude.environment environment ∧
    KeepsTables StructuralPrelude.environment environment := by
  have data {k : Name} {ci : ConstantInfo} (found : StructuralPrelude.environment.find? k = some ci) :=
    Env.find?_name found ▸ List.all_eq_true.mp copied ci (Env.find?_mem found)
  constructor
  · intro k ci found
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).1
  · intro k hit
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem authenticated : pointRecordsOK environment = true := by decide

end VLean.TermAdmission.NatShiftLeftPrelude
