/- Nat.le.casesOn at slot 69: Nat.le.rec whose step minor ignores the induction hypothesis. -/
import Proof.TermAdmission.NatLeFamily

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatLeFamily
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)

def stepT : Expr :=
  .pi N (.pi (leAt a (.bvar 0)) (.app (.app motive (.app S (.bvar 1))) (apps ST [a,.bvar 1,.bvar 0])))

/-- `Nat.le.casesOn`'s type. -/
def casesType : Expr :=
  (.pi N (.pi (.pi N (.pi (.app (.app F (.bvar 1)) (.bvar 0)) P)) (.pi N (.pi (.app (.app F (.bvar 2)) (.bvar 0)) (.pi (.app (.app (.bvar 2) (.bvar 3)) (.app RF (.bvar 3))) (.pi (.pi N (.pi (.app (.app F (.bvar 5)) (.bvar 0)) (.app (.app (.bvar 5) (.app S (.bvar 1))) (.app (.app (.app ST (.bvar 6)) (.bvar 1)) (.bvar 0))))) (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))))

/-- `Nat.le.casesOn`'s value: `Nat.le.rec` with a step minor that ignores the induction hypothesis. -/
def casesValue : Expr :=
  (.lam N (.lam (.pi N (.pi (.app (.app F (.bvar 1)) (.bvar 0)) P)) (.lam N (.lam (.app (.app F (.bvar 2)) (.bvar 0)) (.lam (.app (.app (.bvar 2) (.bvar 3)) (.app RF (.bvar 3))) (.lam (.pi N (.pi (.app (.app F (.bvar 5)) (.bvar 0)) (.app (.app (.bvar 5) (.app S (.bvar 1))) (.app (.app (.app ST (.bvar 6)) (.bvar 1)) (.bvar 0))))) (.app (.app (.app (.app (.app (.app R (.bvar 5)) (.bvar 4)) (.bvar 1)) (.lam N (.lam (.app (.app F (.bvar 6)) (.bvar 0)) (.lam (.app (.app (.bvar 6) (.bvar 1)) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1)))))) (.bvar 3)) (.bvar 2))))))))

variable {G : Context}

def tt : Expr := .fvar 3 (leAt a (.fvar 2 N))
def rr : Expr := .fvar 4 reflMinorType
def ss : Expr := .fvar 5 stepT
def mm : Expr := .fvar 2 N
def xl : Expr := .fvar 6 N
def hl : Expr := .fvar 7 (leAt a xl)

theorem stepTChecked (hN : G.1.constType 0 0 (.sort L) 0) (hS : G.1.constType 2 0 (.pi N N) 0)
    (hF : G.1.constType 65 0 formerType 0) (hST : G.1.constType 67 0 stepType 0) :
    Core.Check G.1 G.2 stepT P := by
  have mot := fvarChecked (G := G) 1 motType rfl
  have cx := fvarChecked (G := G) 4 N rfl
  have ch := fvarChecked (G := G) 5 (leAt a x) rfl
  have body : Core.Check G.1 G.2 stepBodyType P :=
    motiveApplied mot (succChecked hS cx rfl) (stepAppChecked hST) rfl rfl
  have c2 := checkPiAt (G := G) (d := 5) (leChecked hF (fvarChecked 0 N rfl) cx rfl rfl) body
    (.limax_same _) (by decide) (by decide) rfl rfl
  have c3 := checkPiAt (G := G) (d := 4) (constAt hN rfl rfl rfl) c2 (.limax_zero_r _)
    (by decide) (by decide) rfl rfl
  exact c3

def minorE : Expr :=
  .lam N (.lam (.app (.app F a) (.bvar 0)) (.lam (.app (.app motive (.bvar 1)) (.bvar 0))
    (.app (.app ss (.bvar 2)) (.bvar 1))))

theorem checkBodyCases (hN : G.1.constType 0 0 (.sort L) 0) (hS : G.1.constType 2 0 (.pi N N) 0)
    (hF : G.1.constType 65 0 formerType 0) (hST : G.1.constType 67 0 stepType 0)
    (hR : G.1.constType 68 0 recType 0) :
    Core.Check G.1 G.2 (apps R [a,motive,rr,minorE,mm,tt]) (.app (.app motive mm) tt) := by
  have mot := fvarChecked (G := G) 1 motType rfl
  have start := constAt (G := G) hR rfl rfl rfl
  have f1 := appCheck (Γ := G) (A := _) (B := _) start (fvarChecked 0 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  have f2 := appCheck (Γ := G) (A := _) (B := _) f1 mot rfl (by decide) ⟨rfl,rfl⟩
  have f3 := appCheck (Γ := G) (A := _) (B := _) f2 (fvarChecked 4 reflMinorType rfl) rfl (by decide) ⟨rfl,rfl⟩
  have sc := fvarChecked (G := G) 5 stepT rfl
  have cx := fvarChecked (G := G) 6 N rfl
  have ch := fvarChecked (G := G) 7 (leAt a xl) rfl
  have call : Core.Check G.1 G.2 (.app (.app ss xl) hl) (.app (.app motive (.app S xl)) (apps ST [a,xl,hl])) := by
    have u1 := appCheck (Γ := G) (A := _) (B := _) sc cx rfl (by decide) ⟨rfl,rfl⟩
    exact appCheck (Γ := G) (A := _) (B := _) u1 ch rfl (by decide) ⟨rfl,rfl⟩
  have ih : Core.Check G.1 G.2 (.app (.app motive xl) hl) P := motiveApplied mot cx ch rfl rfl
  have inner := lamCheck (Γ := G) (D := .app (.app motive xl) hl) (b := .app (.app ss xl) hl)
    (T := .app (.app motive (.app S xl)) (apps ST [a,xl,hl])) (d := 8) (l := .zero)
    ih call (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,motType,ss,xl,hl,a,ST,leAt,F,S,N,stepT,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide)
  have mid := lamCheck (Γ := G) (D := .app (.app F a) xl) (b := .lam (.app (.app motive xl) (.bvar 0)) (.app (.app ss xl) (.bvar 1)))
    (d := 7) (l := .zero) (leChecked hF (fvarChecked 0 N rfl) cx rfl rfl) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,motType,ss,xl,hl,a,ST,leAt,F,S,N,stepT,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide)
  have outer := lamCheck (Γ := G) (D := N) (b := .lam (.app (.app F a) (.bvar 0)) (.lam (.app (.app motive (.bvar 1)) (.bvar 0))
    (.app (.app ss (.bvar 2)) (.bvar 1)))) (d := 6) (l := L) (constAt hN rfl rfl rfl) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,motType,ss,xl,hl,a,ST,leAt,F,S,N,stepT,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide)
  have f4 := appCheck (Γ := G) (A := _) (B := _) f3 outer rfl (by decide) ⟨rfl,rfl⟩
  have f5 := appCheck (Γ := G) (A := _) (B := _) f4 (fvarChecked 2 N rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := _) (B := _) f5 (fvarChecked 3 (leAt a mm) rfl) rfl (by decide) ⟨rfl,rfl⟩


structure Slots (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  succ : G.1.constType 2 0 (.pi N N) 0
  le : G.1.constType 65 0 formerType 0
  refl : G.1.constType 66 0 reflType 0
  step : G.1.constType 67 0 stepType 0
  recur : G.1.constType 68 0 recType 0

theorem casesFormed (s : Slots G) : HasSort G casesType .zero := by
  have mot := fvarChecked (G := G) 1 motType rfl
  have cC : Core.Check G.1 G.2 (.app (.app motive mm) tt) P :=
    motiveApplied mot (fvarChecked 2 N rfl) (fvarChecked 3 (leAt a mm) rfl) rfl rfl
  refine ⟨_,?_,.inl rfl⟩
  exact piCheck (Γ := G) (A := N) (B := _) (constAt s.nat rfl rfl rfl)
    (piCheck (Γ := G) (A := _) (B := _) (motTypeChecked s.nat s.le)
      (piCheck (Γ := G) (A := N) (B := _) (constAt s.nat rfl rfl rfl)
        (piCheck (Γ := G) (A := _) (B := _) (leChecked s.le (fvarChecked 0 N rfl) (fvarChecked 2 N rfl) rfl rfl)
          (piCheck (Γ := G) (A := _) (B := _) (reflMinorChecked s.refl)
            (piCheck (Γ := G) (A := _) (B := _) (stepTChecked s.nat s.succ s.le s.step) cC (.limax_same _) rfl)
            (.limax_same _) rfl)
          (.limax_same _) rfl)
        (.limax_zero_r _) rfl)
      (.limax_zero_r _) rfl)
    (.limax_zero_r _) rfl


theorem casesChecked (s : Slots G) :
    ∃ inferred, Core.Check G.1 G.2 casesValue inferred ∧ inferred = casesType := by
  have top : Core.Check G.1 G.2 casesValue _ :=
    lamCheck (Γ := G) (D := N) (b := _) (T := _) (d := 0) (l := L) (constAt s.nat rfl rfl rfl)
      (lamCheck (Γ := G) (D := motType) (b := _) (T := _) (d := 1) (l := L) (motTypeChecked s.nat s.le)
        (lamCheck (Γ := G) (D := N) (b := _) (T := _) (d := 2) (l := L) (constAt s.nat rfl rfl rfl)
          (lamCheck (Γ := G) (D := leAt a mm) (b := _) (T := _) (d := 3) (l := .zero)
            (leChecked s.le (fvarChecked 0 N rfl) (fvarChecked 2 N rfl) rfl rfl)
            (lamCheck (Γ := G) (D := reflMinorType) (b := _) (T := _) (d := 4) (l := .zero) (reflMinorChecked s.refl)
              (lamCheck (Γ := G) (D := stepT) (b := _) (T := _) (d := 5) (l := .zero)
                (stepTChecked s.nat s.succ s.le s.step)
                (checkBodyCases s.nat s.succ s.le s.step s.recur) (by decide) ⟨rfl,rfl⟩
                (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide))
              (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide))
            (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide))
          (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide))
        (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide))
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,Example.close,ib,x,h,ih,motive,motType,ss,rr,tt,mm,xl,hl,a,ST,RF,leAt,F,S,N,stepT,reflMinorType,apps,P,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) (by decide)
  exact ⟨_,top,rfl⟩


def casesName : ConLeche.Name := root.str "casesOn"
/-- `Nat.le.casesOn` at index 69, as a transparent definition. -/
def casesPoint : Point := ⟨69,casesName,0,casesType,.definition casesValue⟩

theorem casesStep {reserved : Point → Prop} {before : Context} (s : Slots before)
    (fresh : Fresh before 69) (authentic : reserved casesPoint) :
    PointStep reserved before casesPoint (publishPoint before casesPoint) := by
  obtain ⟨inferred,check,eq⟩ := casesChecked s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ .zero (casesFormed s) ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,inferred,check,.inl eq⟩
  · intro proof bad; cases bad

theorem casesUnprotected : casesName ∉ Reserved.protectedNames := by decide

theorem casesStepFor {before : Context} (prior : List Declaration) (s : Slots before) (fresh : Fresh before 69) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before casesPoint (publishPoint before casesPoint) :=
  casesStep s fresh (fun h => absurd h casesUnprotected)

end VLean.TermAdmission.NatLeFamily
