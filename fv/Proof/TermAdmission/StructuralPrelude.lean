/- The checker validates the structural arithmetic closure on top of the
small basis, including its List records. Use the same positional universe
names as the history model and keep just the requested export dependencies. -/
import Proof.TermAdmission.SmallBasis
import ConLeche.Model.IndTier
import Spec.ArithmeticCertificate.Data
import Lean

namespace VLean.TermAdmission.StructuralPrelude
open ConLeche ConLeche.Model

def names : List Name :=
  [natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, boolTrueName, boolFalseName]

/-- The generator writes the small basis and structural closure first.
The end of the prefix is the last structural declaration, Nat.pow. -/
def declarations : List Declaration :=
  let input := ArithmeticCertificateData.declarations.toList
  input.take (input.findIdx (fun d => d.names.contains natPowName) + 1)

section
deriving instance Lean.ToExpr for ConLeche.Name
deriving instance Lean.ToExpr for ConLeche.Level
deriving instance Lean.ToExpr for ConLeche.Literal
deriving instance Lean.ToExpr for ConLeche.Expr
deriving instance Lean.ToExpr for ConLeche.ConstantVal
deriving instance Lean.ToExpr for ConLeche.IndCaps
deriving instance Lean.ToExpr for ConLeche.RecRuleFire
deriving instance Lean.ToExpr for ConLeche.RecRule
deriving instance Lean.ToExpr for ConLeche.ReducibilityHint
deriving instance Lean.ToExpr for ConLeche.ConstantInfo
deriving instance Lean.ToExpr for ConLeche.QuotKind
deriving instance Lean.ToExpr for ConLeche.Declaration
deriving instance Lean.ToExpr for ConLeche.ProjTable
deriving instance Lean.ToExpr for ConLeche.Env

-- Quote the candidate environment once. The proof below checks it against
-- the pure checker, so neither the elaborator nor native evaluation is an axiom.
open Lean in
elab "structuralEnvironment%" : term => do
  match checkDeclsPure .verified (pureOps .verified) [] declarations with
  | .error msg => throwError "checking structural declarations: {repr msg}"
  | .ok E => return Lean.toExpr E

set_option maxRecDepth 100000 in
def environment : Env := structuralEnvironment%
end


private def run := checkDeclsPure .verified (pureOps .verified) [] declarations

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 50000000 in
private theorem accepted : run = .ok environment := by cbv

theorem invariant (V : Type _) [ConLeche.SetTheory V] : FoldInv V environment :=
  checkDeclsPure_inv (indTier (V := V)) accepted

theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V environment, LfpCover m [] :=
  (invariant V).model

private theorem copied : SmallBasis.env.consts.all (fun ci => environment.find? ci.name == some ci) = true := by
  decide

theorem keepsBasis : Keeps SmallBasis.env environment := by
  intro k ci found
  have eq := List.all_eq_true.mp copied ci (Env.find?_mem found)
  exact Env.find?_name found ▸ beq_iff_eq.mp eq

theorem quotientVacant (k : Name) (h : k ∈ [quotName,quotMkName,quotLiftName,quotIndName,quotSoundName]) :
    environment.find? k = none := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

end VLean.TermAdmission.StructuralPrelude
