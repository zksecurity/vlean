import Proof.CoreSoundness.RecursiveSound
import Proof.CoreSoundness.StructureModel

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
variable {s : Environment} {ds : ProjectionRows.Declarations}

theorem derive {f : Fact} (h : Row s ds (Provable s ds) f) : Provable s ds f :=
  Derivation.step _ h (fun _ h => h)

theorem baseStep {f : Fact} (h : BaseRow s binderConditions (Provable s ds) f) : Provable s ds f :=
  derive (.base h)

theorem compareReduction {a b : Expr} (step : Provable s ds (.red a b)) (shape : Shape s b)
    (cl : closedPair a b) : Provable s ds (.defeq a b true) :=
  baseStep (.defeq_red a b b true true false step (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shape) ⟨cl.1,cl.2,.inr rfl⟩)

theorem checkConversion {a b : Expr} (k : Nat) (conv : Provable s ds (.defeq a b true))
    (cl : closedPair a b) :
    Provable s ds (.check (.app (.fvar (k+1) (.pi b (.sort .zero))) (.fvar k a)) (.sort .zero)) := by
  apply baseStep
  apply BaseRow.check_app _ _ (.pi b (.sort .zero)) b (.sort .zero) a _
  · exact baseStep (.check_fvar _ _ ⟨rfl,by simp [Expr.lbr,cl.2]⟩)
  · exact .inl rfl
  · exact baseStep (.check_fvar _ _ ⟨rfl,cl.1⟩)
  · exact fun _ => conv
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact ⟨rfl,rfl⟩

theorem compareArguments {a b t : Expr} (k : Nat) (conv : Provable s ds (.defeq a b true))
    (cl : closedPair a b) :
    Provable s ds (.defeq (.app (.fvar k t) a) (.app (.fvar k t) b) true) := by
  have shape (x : Expr) : Shape s (.app (.fvar k t) x) :=
    .shape_other _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial
  exact baseStep (.defeq_app _ _ _ _ true true (fun ne => (ne rfl).elim) (fun _ => conv)
    (shape a) (shape b) ⟨by simp [Expr.lbr,cl.1],by simp [Expr.lbr,cl.2],.inr rfl⟩)

end VLean.CoreSoundness.Recursive
