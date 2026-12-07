import Spec.Rules.LevelConstruction

namespace VLean.TermAdmission.Example
open VLean.Core

private def peel : Level → Level × Nat
  | .succ u => ((peel u).1,(peel u).2+1)
  | u => (u,0)

private theorem peeled (u : Level) : LOffset u (peel u).1 (peel u).2 := by
  induction u <;> first | exact .loffset_succ _ _ _ (by assumption) | exact .loffset_base _ (by intro z h; cases h)

syntax "familyOrderFact" : tactic
macro_rules | `(tactic| familyOrderFact) => `(tactic|
  solve | refine LLt.llt_offset _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_zero _ _ _ _ _ (peeled _) (peeled _) ?_; intro h; cases h
        | refine LLt.llt_max _ _ _ _ _ _ _ (peeled _) (peeled _) ?_; first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,_,rfl⟩
        | exact LLt.llt_imax _ _ _ _ _ _ _ (peeled _) (peeled _)
        | refine LLt.llt_param _ _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_lhs _ _ _ _ false _ _ _ _ (peeled _) (peeled _) ?_; familyOrderFact
        | refine LLt.llt_lhs _ _ _ _ true _ _ _ _ (peeled _) (peeled _) ?_; familyOrderFact
        | refine LLt.llt_rhs _ _ _ _ false _ _ _ (peeled _) (peeled _) ?_; familyOrderFact
        | refine LLt.llt_rhs _ _ _ _ true _ _ _ (peeled _) (peeled _) ?_; familyOrderFact)

syntax "familyDistinctFact" : tactic
macro_rules | `(tactic| familyDistinctFact) => `(tactic| solve | left; familyOrderFact | right; familyOrderFact)

syntax "familyMaxFact" : tactic
macro_rules | `(tactic| familyMaxFact) => `(tactic|
  solve | apply LMaxS.lmax_same | apply LMaxS.lmax_zero_l | apply LMaxS.lmax_zero_r
        | apply LMaxS.lmax_absorb_l; first | exact Or.inl rfl | exact Or.inr rfl
        | apply LMaxS.lmax_absorb_r; first | exact Or.inl rfl | exact Or.inr rfl
        | exact LMaxS.lmax_offset _ _ _ _ _ (peeled _) (peeled _)
        | refine LMaxS.lmax_plain _ _ _ _ _ _ ?_ ?_ (peeled _) (peeled _) ?_ ?_ ?_ <;>
            first | intro h; cases h | familyDistinctFact | trivial | constructor <;> familyDistinctFact)

syntax "familyImaxFact" : tactic
macro_rules | `(tactic| familyImaxFact) => `(tactic|
  solve | apply LIMaxS.limax_same | apply LIMaxS.limax_zero_l | apply LIMaxS.limax_zero_r
        | apply LIMaxS.limax_one_l; rfl | apply LIMaxS.limax_pos <;> first | rfl | familyMaxFact
        | apply LIMaxS.limax_plain <;> first | rfl | intro h; cases h | familyDistinctFact)

end VLean.TermAdmission.Example
