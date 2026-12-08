/- `PSigma.casesOn` at slot 233: `PSigma.rec` with a minor that ignores nothing, as exported. -/
import Proof.TermAdmission.PSigmaBlock
import Proof.TermAdmission.EqualityElimination

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.PSigmaCasesOn
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck appInfer bind agrees bindCorrect close closable closePis closeLams)
open VLean.TermAdmission.EqualityElimination (lamCheck)
open NatAddWitness.PProdBlock (v0 v1 v2 S piAt)
open PSigmaBlock

/-- `PSigma.casesOn`'s exported type. -/
def casesType : Expr :=
  .pi (.sort v1) (.pi (.pi (.bvar 0) (.sort v2)) (.pi (.pi (.app (.app F (.bvar 1)) (.bvar 0)) (.sort v0))
    (.pi (.app (.app F (.bvar 2)) (.bvar 1))
      (.pi (.pi (.bvar 3) (.pi (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 3) (apps C [.bvar 5,.bvar 4,.bvar 1,.bvar 0]))))
        (.app (.bvar 2) (.bvar 1))))))

/-- `PSigma.casesOn`'s exported value. -/
def casesValue : Expr :=
  .lam (.sort v1) (.lam (.pi (.bvar 0) (.sort v2)) (.lam (.pi (.app (.app F (.bvar 1)) (.bvar 0)) (.sort v0))
    (.lam (.app (.app F (.bvar 2)) (.bvar 1))
      (.lam (.pi (.bvar 3) (.pi (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 3) (apps C [.bvar 5,.bvar 4,.bvar 1,.bvar 0]))))
        (.app (.app (.app (.app (.app (.const 232 [v0,v1,v2]) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (.lam (.bvar 4) (.lam (.app (.bvar 4) (.bvar 0)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))
          (.bvar 1))))))

def casesName : ConLeche.Name := name.str "casesOn"
def casesPoint : Point := ⟨233,casesName,3,casesType,.definition casesValue⟩

theorem casesClosedType : Closed 3 casesType := ⟨rfl,rfl,by decide⟩
theorem casesClosedValue : Closed 3 casesValue := ⟨rfl,rfl,by decide⟩

def tv : Expr := .fvar 3 atAB
def mn : Expr := .fvar 4 minorTy
def x5 : Expr := .fvar 5 A
def y6 : Expr := .fvar 6 (.app B x5)

section Typing
variable {G : Context}

private theorem lamBind {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

theorem btSort : Core.Check G.1 G.2 BT (.sort (.max v1 (.succ v2))) :=
  piCheck (Γ := G) (A := A) (B := .sort v2) checkA (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

theorem checkMot : Core.Check G.1 G.2 mot motTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem checkT : Core.Check G.1 G.2 tv atAB := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem minorSort (hF : G.1.constType 230 2 psigmaFormer 0) (hC : G.1.constType 231 2 (psigmaCtor 230) 0) :
    Core.Check G.1 G.2 minorTy (.sort (.imax v1 (.imax v2 v0))) := by
  have motC : Core.Check G.1 G.2 mot motTy := checkMot
  have mval : Core.Check G.1 G.2 (.app mot value) (.sort v0) :=
    appCheck (Γ := G) (A := atAB) (B := .sort v0) motC (checkValue hC) rfl (by decide)
      ⟨by simp [Expr.lbr,mot,motTy,PSigmaBlock.value,atAB,F,A,B,BT,C,x,y,apps],rfl⟩
  have fieldY := piAt (Γ := G) (d := 5) (checkBx (G := G)) mval (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 4) (checkA (G := G)) fieldY (by familyImaxFact) (by decide) (by decide) rfl rfl


theorem formedCases (hF : G.1.constType 230 2 psigmaFormer 0) (hC : G.1.constType 231 2 (psigmaCtor 230) 0) :
    ∃ k, HasSort G casesType k := by
  have cAB := checkAtAB (G := G) hF
  have mt : Core.Check G.1 G.2 (.app mot tv) (.sort v0) :=
    appCheck (Γ := G) (A := atAB) (B := .sort v0) checkMot checkT rfl (by decide) ⟨by simp [Expr.lbr,mot,motTy,tv,atAB,F,A,B,BT],rfl⟩
  have motSort : Core.Check G.1 G.2 motTy (.sort _) :=
    piCheck (Γ := G) (A := atAB) (B := .sort v0) cAB (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have body := piAt (Γ := G) (d := 4) (A := minorTy) (minorSort hF hC) mt (by familyImaxFact) (by decide) (by decide) rfl rfl
  have tPi := piAt (Γ := G) (d := 3) cAB body (by familyImaxFact) (by decide) (by decide) rfl rfl
  have motPi := piAt (Γ := G) (d := 2) motSort tPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  have bPi := piAt (Γ := G) (d := 1) (A := BT) btSort motPi (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort v1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) bPi
    (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

end Typing

end VLean.TermAdmission.PSigmaCasesOn
