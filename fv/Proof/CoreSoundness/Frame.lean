import Proof.CoreSoundness.TermScope
import Proof.CoreSoundness.Substitution

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core (TermScoped)

private theorem wellScoped (n : Names) (r : Reindexing) (e : Expr) (sc : TermScoped r.available e)
    (d : Nat) (bound : ∀ i, r.available i → i < e.fvb → r.index i < d) :
    ConLeche.Expr.WScoped d (term n r.index e) := by
  induction e generalizing d <;> simp_all only [TermScoped, Expr.fvb, term, ConLeche.Expr.WScoped]
  case fvar i t ih =>
    refine ⟨bound _ sc.1 (by omega), ih trivial _ ?_⟩
    intro j hj lt
    exact r.ordered j i hj sc.1 (Nat.lt_of_lt_of_le lt sc.2.2.1)
  all_goals first | trivial | grind

private theorem leafBounds (n : Names) (r : Reindexing) (e : Expr) (sc : TermScoped r.available e) :
    ConLeche.Expr.LeavesBounded (term n r.index e) := by
  induction e <;> simp_all [TermScoped, term, ConLeche.Expr.LeavesBounded, ConLeche.Expr.fvarLeaves,
    ConLeche.Expr.looseBVarsBounded_iff, boundedTerm] <;> grind

theorem frameOfValidStore (names : Names) (r : Reindexing) (e : Expr)
    (valid : TermScoped r.available e) (closed : e.lbr = 0) :
    ConLeche.Sem.Frame r.depth (term names r.index e) :=
  ⟨wellScoped names r e valid r.depth (fun i hi _ => r.below i hi),
    ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm, closed]; exact Nat.le_refl _),
    leafBounds names r e valid⟩

end VLean.CoreSoundness
