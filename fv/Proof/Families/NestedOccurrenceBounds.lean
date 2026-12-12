import Spec.Rules.Families.NestedSources
import Proof.Families.Former
import Proof.CoreSoundness.Substitution
import ConLeche.Kernel.ExprOps

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness

theorem encodeLevelsDefined (ps : List ConLeche.Name) (e : Expr)
    (h : exprLpb e ≤ ps.length) :
    (encode ps e).allLevelParamsDefined ps = true := by
  exact VLean.Core.Families.templateLevels indexNames ps e h

theorem encodeBvarBound (ps : List ConLeche.Name) (e : Expr) :
    (encode ps e).bvarBound = e.lbr := by
  exact boundedTerm _ _ _

theorem encodeLooseBVarsBounded (ps : List ConLeche.Name) (e : Expr) (k : Nat) :
    (encode ps e).looseBVarsBounded k = true ↔ e.lbr ≤ k := by
  rw [ConLeche.Expr.looseBVarsBounded_iff, encodeBvarBound]

theorem encodeFvarRange (ps : List ConLeche.Name) (e : Expr) :
    (encode ps e).fvarRange = e.fvb := by
  induction e <;> simp_all [encode, term, ConLeche.Expr.fvarRange, Expr.fvb, Nat.max_assoc]

theorem encodeHasFvarFalse (ps : List ConLeche.Name) (e : Expr) :
    (encode ps e).hasFvar = false ↔ e.fvb = 0 := by
  rw [ConLeche.Expr.hasFvar_eq_false_iff, encodeFvarRange]

end VLean.Core.Families.Nested.PublicCheck
