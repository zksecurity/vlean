/- `outParam` at slot 81: the transparent definition `fun α => α` over `Sort u`. -/
import Proof.TermAdmission.NatLtWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessOutParam
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open EqualityElimination (lamCheck)

def opName : ConLeche.Name := .str .anonymous "outParam"
private abbrev u : Level := .param 0
def opType : Expr := .pi (.sort u) (.sort u)
def opValue : Expr := .lam (.sort u) (.bvar 0)
def opPoint : Point := ⟨81,opName,1,opType,.definition opValue⟩

theorem formed {G : Context} : HasSort G opType (.succ u) := by
  have s : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  exact ⟨_,piCheck (Γ := G) (A := .sort u) (B := .sort u) s s (by familyImaxFact) rfl,.inl rfl⟩


theorem checked {G : Context} : Core.Check G.1 G.2 opValue opType :=
  lamCheck (Γ := G) (D := .sort u) (b := .bvar 0) (T := .sort u) (d := 0) (l := .succ u)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (fresh : Fresh G 81) (matched : auth opPoint) :
    PointStep auth G opPoint (publishPoint G opPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ _ formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,opType,checked,.inl rfl⟩

end VLean.TermAdmission.NatWitnessOutParam
