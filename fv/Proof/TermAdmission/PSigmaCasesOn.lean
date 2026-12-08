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

def ml : Expr := .lam A (Example.bind 5 0 (.lam (.app B x5) (Example.bind 6 0 (.app (.app mn x5) y6))))
def recBody : Expr :=
  .app (.app (.app (.app (.app (.const 232 [v0,v1,v2]) A) B) mot) ml) tv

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

theorem checkedCases (hF : G.1.constType 230 2 psigmaFormer 0) (hC : G.1.constType 231 2 (psigmaCtor 230) 0)
    (hR : G.1.constType 232 3 recTy 0) : Core.Check G.1 G.2 casesValue casesType := by
  have cAB := checkAtAB (G := G) hF
  have motC : Core.Check G.1 G.2 mot motTy := checkMot
  have mval : Core.Check G.1 G.2 (.app mot PSigmaBlock.value) (.sort v0) :=
    appCheck (Γ := G) (A := atAB) (B := .sort v0) motC (checkValue hC) rfl (by decide)
      ⟨by simp [Expr.lbr,mot,motTy,PSigmaBlock.value,atAB,F,A,B,BT,C,x,y,apps],rfl⟩
  have mt : Core.Check G.1 G.2 (.app mot tv) (.sort v0) :=
    appCheck (Γ := G) (A := atAB) (B := .sort v0) checkMot checkT rfl (by decide) ⟨by simp [Expr.lbr,mot,motTy,tv,atAB,F,A,B,BT],rfl⟩
  have motSort : Core.Check G.1 G.2 motTy (.sort _) :=
    piCheck (Γ := G) (A := atAB) (B := .sort v0) cAB (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have mnC : Core.Check G.1 G.2 mn minorTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have x5C : Core.Check G.1 G.2 x5 A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have y6C : Core.Check G.1 G.2 y6 (.app B x5) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have bx5 : Core.Check G.1 G.2 (.app B x5) (.sort v2) :=
    appCheck (Γ := G) (A := A) (B := .sort v2) checkB x5C rfl (by decide) ⟨rfl,rfl⟩
  have e1 := appCheck (Γ := G) (A := A) (B := .pi (.app B (.bvar 0)) (.app mot (apps C [A,B,.bvar 1,.bvar 0])))
    mnC x5C rfl (by decide) ⟨rfl,rfl⟩
  have e2 := appCheck (Γ := G) (A := .app B x5) (B := .app mot (apps C [A,B,x5,.bvar 0])) e1 y6C rfl (by decide)
    ⟨rfl,rfl⟩
  have l2 := lamBind (G := G) (d := 6) (D := .app B x5) (e := .app (.app mn x5) y6)
    (T := .app mot (apps C [A,B,x5,y6])) bx5 e2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr]) (by decide) rfl
  have l1 := lamBind (G := G) (d := 5) (D := A) (e := .lam (.app B x5) (Example.bind 6 0 (.app (.app mn x5) y6)))
    (T := .pi (.app B x5) (.app mot (apps C [A,B,x5,.bvar 0]))) checkA l2 (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr]) (by decide) rfl
  have c0 : Core.Check G.1 G.2 (.const 232 [v0,v1,v2]) recTy :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hR recLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := _) (B := _) c0 (checkA (G := G)) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := _) (B := _) c1 (checkB (G := G)) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := _) (B := _) c2 motC rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheck (Γ := G) (A := _) (B := _) c3 l1 rfl (by decide) ⟨by decide,by decide⟩
  have c5 := appCheck (Γ := G) (A := _) (B := _) c4 (checkT (G := G)) rfl (by decide) ⟨by decide,by decide⟩
  have m4 := lamBind (G := G) (d := 4) (D := minorTy) (e := recBody) (T := .app mot tv) (minorSort hF hC) c5
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.close,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,x,y,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr,recBody,ml]) (by decide) rfl
  have m3 := lamBind (G := G) (d := 3) (D := atAB) (e := .lam minorTy (Example.bind 4 0 recBody))
    (T := .pi minorTy (Example.bind 4 0 (.app mot tv))) cAB m4
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.close,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,x,y,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr,recBody,ml]) (by decide) rfl
  have m2 := lamBind (G := G) (d := 2) (D := motTy) (e := .lam atAB (Example.bind 3 0 (.lam minorTy (Example.bind 4 0 recBody))))
    (T := .pi atAB (Example.bind 3 0 (.pi minorTy (Example.bind 4 0 (.app mot tv))))) motSort m3
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.close,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,x,y,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr,recBody,ml]) (by decide) rfl
  have m1 := lamBind (G := G) (d := 1) (D := BT)
    (e := .lam motTy (Example.bind 2 0 (.lam atAB (Example.bind 3 0 (.lam minorTy (Example.bind 4 0 recBody))))))
    (T := .pi motTy (Example.bind 2 0 (.pi atAB (Example.bind 3 0 (.pi minorTy (Example.bind 4 0 (.app mot tv))))))) btSort m2
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.close,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,x,y,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr,recBody,ml]) (by decide) rfl
  exact lamBind (G := G) (d := 0) (D := .sort v1)
    (e := .lam BT (Example.bind 1 0 (.lam motTy (Example.bind 2 0 (.lam atAB (Example.bind 3 0 (.lam minorTy (Example.bind 4 0 recBody))))))))
    (T := .pi BT (Example.bind 1 0 (.pi motTy (Example.bind 2 0 (.pi atAB (Example.bind 3 0 (.pi minorTy (Example.bind 4 0 (.app mot tv))))))))) 
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) m1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.close,A,B,BT,mot,motTy,atAB,F,C,PSigmaBlock.value,minorTy,x,y,tv,mn,x5,y6,apps,Expr.fvb,Expr.lbr,recBody,ml]) (by decide) rfl

end Typing

/-- The point step at any context carrying the PSigma block's three slots. -/
theorem casesStep {reserved : Point → Prop} {before : Context}
    (hF : before.1.constType 230 2 psigmaFormer 0) (hC : before.1.constType 231 2 (psigmaCtor 230) 0)
    (hR : before.1.constType 232 3 recTy 0) (fresh : Fresh before 233) (authentic : reserved casesPoint) :
    PointStep reserved before casesPoint (publishPoint before casesPoint) := by
  obtain ⟨k,hk⟩ := formedCases hF hC
  refine .admit fresh authentic casesClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨casesClosedValue,casesType,checkedCases hF hC hR,.inl rfl⟩
  · intro proof bad; cases bad

theorem casesUnprotected : casesName ∉ Reserved.protectedNames := by decide

/-- The step under a history's own reserved predicate. -/
theorem casesStepFor {before : Context} (prior : List Declaration)
    (hF : before.1.constType 230 2 psigmaFormer 0) (hC : before.1.constType 231 2 (psigmaCtor 230) 0)
    (hR : before.1.constType 232 3 recTy 0) (fresh : Fresh before 233) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before casesPoint (publishPoint before casesPoint) :=
  casesStep hF hC hR fresh (fun h => absurd h casesUnprotected)

/-- A history naming the three block slots. -/
def reference : Reserved.History := fun i =>
  if i = 230 then some name
  else if i = 231 then some (name.str "mk")
  else if i = 232 then some (name.str "rec")
  else none

theorem casesMatched : Reserved.pointMatches reference casesPoint = true := by decide

end VLean.TermAdmission.PSigmaCasesOn
