import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels

set_option autoImplicit false
namespace VLean.Core.Families.Example.Enumeration
open CoreSoundness
open CoreSoundness.Recursive (baseFull)

def typeSort := Level.succ .zero
def motiveLevel := Level.param 0
def choice := Expr.const 0 []
def left := Expr.const 1 []
def right := Expr.const 2 []
def motiveType := Expr.pi choice (.sort motiveLevel)
def motive := Expr.fvar 0 motiveType
def leftMinor := Expr.fvar 1 (.app motive left)
def rightMinor := Expr.fvar 2 (.app motive right)
def major := Expr.fvar 3 choice
def pre := [motive,leftMinor,rightMinor]

def recTy := Expr.pi motiveType (.pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
  (.pi choice (.app (.bvar 3) (.bvar 0)))))
def rhs (i : Nat) := Expr.lam motiveType (.lam (.app (.bvar 0) left)
  (.lam (.app (.bvar 1) right) (.bvar i)))

def name := ConLeche.Name.str .anonymous "Choice"
def leftCtor : Constructor := ⟨⟨1,.str name "left",choice⟩,0,rhs 1⟩
def rightCtor : Constructor := ⟨⟨2,.str name "right",choice⟩,0,rhs 0⟩
def member : Member :=
  ⟨⟨0,name,.sort typeSort⟩,0,[leftCtor,rightCtor],⟨3,.str name "rec",recTy⟩,false⟩
def block : Block := ⟨0,0,[member],false,true⟩
def roles : Roles := fun _ _ => none

variable {Γ : Context}

private theorem fromType {k : Nat} {t : Expr} (hit : Γ.1.constType k 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (cl : t.lbr = 0) :
    Checked.Check Γ.1 Γ.2 (.const k []) t :=
  baseFull (.check_const _ _ 0 _ _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,cl⟩)

private theorem sortRecursor (former : Checked.Check Γ.1 Γ.2 choice (.sort typeSort))
    (l : Checked.Check Γ.1 Γ.2 left choice) (r : Checked.Check Γ.1 Γ.2 right choice) :
    ∃ u, Checked.Check Γ.1 Γ.2 recTy (.sort u) := by
  have motiveSort := piCheck (Γ := Γ) (A := choice) (B := .sort motiveLevel) former
    (baseFull (.check_sort motiveLevel ⟨rfl,rfl⟩)) (w := .max typeSort (.succ motiveLevel)) (by familyImaxFact) rfl
  have motiveCheck : Checked.Check Γ.1 Γ.2 motive motiveType :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have applied {x : Expr} (hx : Checked.Check Γ.1 Γ.2 x choice) (closed : x.lbr = 0) :
      Checked.Check Γ.1 Γ.2 (.app motive x) (.sort motiveLevel) :=
    appCheck (Γ := Γ) (B := .sort motiveLevel) motiveCheck hx closed (by decide)
      ⟨by simp [Expr.lbr,motive,closed],rfl⟩
  have cod : Checked.Check Γ.1 Γ.2 (.pi choice (.app motive (.bvar 0))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .app motive (.bvar 0)) former
      (applied (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl) (.limax_one_l _ rfl) rfl
  -- In this Pi the motive is the only free variable. Its fresh major has
  -- depth one; the depths used by local typechecking need not equal major's.
  have rightPi : Checked.Check Γ.1 Γ.2
      (.pi (.app motive right) (.pi choice (.app motive (.bvar 0)))) (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .pi choice (.app motive (.bvar 0))) (applied r rfl) cod (.limax_same _) rfl
  have leftPi : Checked.Check Γ.1 Γ.2
      (.pi (.app motive left) (.pi (.app motive right) (.pi choice (.app motive (.bvar 0)))))
      (.sort motiveLevel) :=
    piCheck (Γ := Γ) (B := .pi (.app motive right) (.pi choice (.app motive (.bvar 0))))
      (applied l rfl) rightPi (.limax_same _) rfl
  exact ⟨_, piCheck (Γ := Γ) (A := motiveType)
    (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
      (.pi choice (.app (.bvar 3) (.bvar 0)))))
    motiveSort leftPi (w := .imax (.max typeSort (.succ motiveLevel)) motiveLevel) (by familyImaxFact) rfl⟩

end VLean.Core.Families.Example.Enumeration
