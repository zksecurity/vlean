/- `Nat.div.go.match_1` at slot 184: `Nat.casesOn` on the second argument, whose zero alternative
refutes `y < 0` through `Nat.le.casesOn` and `noConfusion_of_Nat`. Every step is generic over the
Nat, order, False, Eq, HEq and constructor-index slots it reads. -/
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDivMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (casesType)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq casesLevels)
open NatLeFamily (constAt fvarChecked sortChecked)
open NatAddWitness.PProdBlock (piAt)
open NatOrderUnfold (ltApp)

private abbrev u : Level := .param 0
private abbrev one : Level := .succ .zero
private def Pr : Expr := .sort .zero
private def FalseC : Expr := .const 153 []
def natLe (x y : Expr) : Expr := .app (.app (.const 65 []) x) y
def eqN (a b : Expr) : Expr := apps (.const 170 [one]) [N,a,b]
def heqE (A a B b : Expr) : Expr := apps (.const 173 [.zero]) [A,a,B,b]
def feE (l : Level) (C p : Expr) : Expr := apps (.const 156 [l]) [C,p]
def ncE (a b e : Expr) : Expr := apps (.const 192 [one]) [N,.const 179 [],a,b,e]
def casesE (m x z s : Expr) : Expr := apps (.const 11 [u]) [m,x,z,s]

/-- `Nat.div.go.match_1`'s type. -/
def matchType : Expr :=
  .pi N (.pi (.pi N (.pi (ltApp (.bvar 1) (.bvar 0)) (.sort u)))
    (.pi N (.pi (ltApp (.bvar 2) (.bvar 0))
      (.pi (.pi N (.pi (ltApp (.bvar 4) (.app S (.bvar 0))) (.app (.app (.bvar 4) (.app S (.bvar 1))) (.bvar 0))))
        (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1))))))

/-- The motive `Nat.casesOn` is applied to. -/
def caseMotive : Expr := .lam N (.pi (ltApp (.bvar 5) (.bvar 0)) (.app (.app (.bvar 5) (.bvar 1)) (.bvar 0)))

def stepOf (y : Expr) : Expr := .app S y

def reflGoal : Expr :=
  .pi (heqE (ltApp (.bvar 6) Z) (.bvar 1) (natLe (stepOf (.bvar 6)) (stepOf (.bvar 6)))
    (.app (.const 66 []) (stepOf (.bvar 6)))) FalseC
def stepGoal : Expr :=
  .pi (heqE (ltApp (.bvar 8) Z) (.bvar 3) (natLe (stepOf (.bvar 8)) (stepOf (.bvar 2)))
    (apps (.const 67 []) [stepOf (.bvar 8),.bvar 2,.bvar 1])) FalseC
def refuteMotive : Expr :=
  .lam N (.lam (natLe (stepOf (.bvar 6)) (.bvar 0))
    (.pi (eqN Z (.bvar 1)) (.pi (heqE (ltApp (.bvar 8) Z) (.bvar 3) (natLe (stepOf (.bvar 8)) (.bvar 2)) (.bvar 1)) FalseC)))
def reflCase : Expr :=
  .lam (eqN Z (stepOf (.bvar 5))) (feE .zero reflGoal (ncE Z (stepOf (.bvar 6)) (.bvar 0)))
def stepCase : Expr :=
  .lam N (.lam (natLe (stepOf (.bvar 6)) (.bvar 0)) (.lam (eqN Z (stepOf (.bvar 1)))
    (feE .zero stepGoal (ncE Z (stepOf (.bvar 2)) (.bvar 0)))))

/-- The refutation of `y < 0`: `Nat.le.casesOn` on `succ y ≤ 0` with two `noConfusion` branches. -/
def refute : Expr :=
  apps (.const 69 []) [stepOf (.bvar 5),refuteMotive,Z,.bvar 0,reflCase,stepCase,
    apps (.const 171 [one]) [N,Z],apps (.const 174 [.zero]) [ltApp (.bvar 5) Z,.bvar 0]]

def zeroCase : Expr :=
  .lam (ltApp (.bvar 4) Z) (feE u (.app (.app (.bvar 4) Z) (.bvar 0)) refute)

def succCase : Expr :=
  .lam N (.lam (ltApp (.bvar 5) (.app S (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))

/-- `Nat.div.go.match_1`'s value. -/
def matchValue : Expr :=
  .lam N (.lam (.pi N (.pi (ltApp (.bvar 1) (.bvar 0)) (.sort u)))
    (.lam N (.lam (ltApp (.bvar 2) (.bvar 0))
      (.lam (.pi N (.pi (ltApp (.bvar 4) (.app S (.bvar 0))) (.app (.app (.bvar 4) (.app S (.bvar 1))) (.bvar 0))))
        (.app (casesE caseMotive (.bvar 2) zeroCase succCase) (.bvar 1))))))

def matchName : ConLeche.Name := (ConLeche.natName.str "div").str "go" |>.str "match_1"
def matchPoint : Point := ⟨184,matchName,1,matchType,.definition matchValue⟩


/-! ## The exported types of the constants the matcher applies -/

def eqType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))))
def eqReflType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.app (.app (.app (.const 170 [(.param 0)]) (.bvar 1)) (.bvar 0)) (.bvar 0))))
def heqType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.sort (.param 0)) (.pi (.bvar 0) (.sort .zero)))))
def heqReflType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.app (.app (.app (.app (.const 173 [(.param 0)]) (.bvar 1)) (.bvar 0)) (.bvar 1)) (.bvar 0))))
def feType : Expr := (.pi (.sort (.param 0)) (.pi (.const 153 []) (.bvar 1)))
/-- `noConfusion_of_Nat`'s type, with `True` at `tr` and `Nat.beq` at `bq`. -/
def ncType (tr bq : Nat) : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.bvar 1) (.pi (.bvar 2) (.pi (.app (.app (.app (.const 170 [(.param 0)]) (.bvar 3)) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.app (.const 18 [(.succ .zero)]) (.lam (.const 15 []) (.sort .zero))) (.const 153 [])) (.const tr [])) (.app (.app (.const bq []) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1)))))))))

/-- What the matcher reads from the history. -/
structure Slots (tr bq : Nat) (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  succTy : G.1.constType 2 0 (.pi N N) 0
  zeroTy : G.1.constType 1 0 N 0
  cases : G.1.constType 11 1 casesType 0
  ltFormer : G.1.constType 79 1 NatWitnessLT.projType 0
  ltInst : G.1.constType 80 0 NatWitnessLT.instType 0
  leFormer : G.1.constType 65 0 NatLeFamily.formerType 0
  leRefl : G.1.constType 66 0 NatLeFamily.reflType 0
  leStep : G.1.constType 67 0 NatLeFamily.stepType 0
  leCases : G.1.constType 69 0 NatLeFamily.casesType 0
  falseTy : G.1.constType 153 0 Pr 0
  falseElim : G.1.constType 156 1 feType 0
  eqF : G.1.constType 170 1 eqType 0
  eqR : G.1.constType 171 1 eqReflType 0
  heqF : G.1.constType 173 1 heqType 0
  heqR : G.1.constType 174 1 heqReflType 0
  heqClass : G.1.natOpClass 173 = 0
  heqElim : G.1.eliminator 173 = false
  ctorIdx : G.1.constType 179 0 NatDec.ctorIdxType 0
  noConf : G.1.constType 192 1 (ncType tr bq) 0
  ltUnfold : NatOrderUnfold.LtUnfold G
  natLtValue : G.1.constValue 70 NatLt.ltValue 0
  natLtType : G.1.constType 70 0 NatLt.ltType 0
  natLtClass : G.1.natOpClass 70 = 0
  natLtElim : G.1.eliminator 70 = false
  leClass : G.1.natOpClass 65 = 0
  leElim : G.1.eliminator 65 = false

section Identity
set_option maxRecDepth 100000
def dumpType : Expr := (.pi (.const 0 []) (.pi (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))) (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 2)) (.bvar 0)) (.pi (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 4) (.app (.const 2 []) (.bvar 1))) (.bvar 0)))) (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1)))))))
def dumpValue : Expr := (.lam (.const 0 []) (.lam (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))) (.lam (.const 0 []) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 2)) (.bvar 0)) (.lam (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 4) (.app (.const 2 []) (.bvar 1))) (.bvar 0)))) (.app (.app (.app (.app (.app (.const 11 [(.param 0)]) (.lam (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.bvar 0)) (.app (.app (.bvar 5) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.const 1 [])) (.app (.app (.const 156 [(.param 0)]) (.app (.app (.bvar 4) (.const 1 [])) (.bvar 0))) (.app (.app (.app (.app (.app (.app (.app (.app (.const 69 []) (.app (.const 2 []) (.bvar 5))) (.lam (.const 0 []) (.lam (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.bvar 0)) (.pi (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.bvar 1)) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 8)) (.const 1 []))) (.bvar 3)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 8))) (.bvar 2))) (.bvar 1)) (.const 153 [])))))) (.const 1 [])) (.bvar 0)) (.lam (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 5))) (.app (.app (.const 156 [.zero]) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 6)) (.const 1 []))) (.bvar 1)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.app (.const 2 []) (.bvar 6)))) (.app (.const 66 []) (.app (.const 2 []) (.bvar 6)))) (.const 153 []))) (.app (.app (.app (.app (.app (.const 192 [(.succ .zero)]) (.const 0 [])) (.const 179 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 6))) (.bvar 0))))) (.lam (.const 0 []) (.lam (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.bvar 0)) (.lam (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 1))) (.app (.app (.const 156 [.zero]) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 8)) (.const 1 []))) (.bvar 3)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 8))) (.app (.const 2 []) (.bvar 2)))) (.app (.app (.app (.const 67 []) (.app (.const 2 []) (.bvar 8))) (.bvar 2)) (.bvar 1))) (.const 153 []))) (.app (.app (.app (.app (.app (.const 192 [(.succ .zero)]) (.const 0 [])) (.const 179 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 2))) (.bvar 0))))))) (.app (.app (.const 171 [(.succ .zero)]) (.const 0 [])) (.const 1 []))) (.app (.app (.const 174 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.const 1 []))) (.bvar 0)))))) (.lam (.const 0 []) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))) (.bvar 1)))))))

theorem typeIdentity : matchType = dumpType := rfl
theorem valueIdentity : matchValue = dumpValue := rfl
end Identity

/-! ## Typing of the applied constants -/

section Typing
variable {tr bq : Nat} {G : Context}

local macro "divLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

def eqAt (w : Level) : Expr := .pi (.sort w) (.pi (.bvar 0) (.pi (.bvar 1) Pr))
def heqAt (w : Level) : Expr := .pi (.sort w) (.pi (.bvar 0) (.pi (.sort w) (.pi (.bvar 0) Pr)))
def feAt (w : Level) : Expr := .pi (.sort w) (.pi FalseC (.bvar 1))

private theorem eqLevels (w : Level) : LInstS eqType [w] (eqAt w) := by unfold eqType eqAt Pr; divLevels
private theorem heqLevels (w : Level) : LInstS heqType [w] (heqAt w) := by unfold heqType heqAt Pr; divLevels
private theorem feLevels (w : Level) : LInstS feType [w] (feAt w) := by unfold feType feAt FalseC; divLevels

private theorem typeN (s : Slots tr bq G) : Core.Check G.1 G.2 N (.sort L) := constAt s.nat rfl rfl rfl
private theorem typeZ (s : Slots tr bq G) : Core.Check G.1 G.2 Z N := constAt s.zeroTy rfl rfl rfl
private theorem typeSucc (s : Slots tr bq G) {x : Expr} (cx : Core.Check G.1 G.2 x N) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app S x) N := NatLeFamily.succChecked s.succTy cx lx

private def projAtZeroT : Expr :=
  .pi (.sort L) (.pi (.app (.const 76 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) Pr)))

private theorem projLevelsT : LInstS NatWitnessLT.projType [.zero] projAtZeroT := by
  unfold NatWitnessLT.projType projAtZeroT Pr; divLevels

theorem typeLt (s : Slots tr bq G) {x y : Expr} (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y N)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (ltApp x y) Pr := by
  have hc : Core.Check G.1 G.2 (.const 79 [.zero]) projAtZeroT :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ltFormer projLevelsT ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort L)
    (B := .pi (.app (.const 76 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) Pr))) hc (typeN s) rfl
    (by decide) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := .app (.const 76 [.zero]) N) (B := .pi N (.pi N Pr)) h1
    (constAt s.ltInst rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩
  have h3 := appCheck (Γ := G) (A := N) (B := .pi N Pr) h2 cx lx (by decide)
    ⟨by simp [Expr.lbr,lx,Core.Families.Example.Natural.N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := Pr) h3 cy ly (by decide)
    ⟨by simp [Expr.lbr,lx,ly,Core.Families.Example.Natural.N],rfl⟩

theorem typeNatLe (s : Slots tr bq G) {x y : Expr} (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y N)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (natLe x y) Pr := by
  have h1 := appCheck (Γ := G) (A := N) (B := .pi N Pr) (constAt s.leFormer rfl rfl rfl) cx lx (by decide)
    ⟨by simp [Expr.lbr,lx,Core.Families.Example.Natural.N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := Pr) h1 cy ly (by decide)
    ⟨by simp [Expr.lbr,lx,ly,Core.Families.Example.Natural.N],rfl⟩

theorem typeEq (s : Slots tr bq G) {a b : Expr} (ca : Core.Check G.1 G.2 a N) (cb : Core.Check G.1 G.2 b N)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.Check G.1 G.2 (eqN a b) Pr := by
  have hc : Core.Check G.1 G.2 (.const 170 [one]) (eqAt one) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.eqF (eqLevels one) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort one) (B := .pi (.bvar 0) (.pi (.bvar 1) Pr)) hc (typeN s) rfl
    (by decide) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := N) (B := .pi N Pr) h1 ca la (by decide)
    ⟨by simp [Expr.lbr,la,Core.Families.Example.Natural.N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := Pr) h2 cb lb (by decide)
    ⟨by simp [Expr.lbr,la,lb,Core.Families.Example.Natural.N],rfl⟩

theorem typeHeq (s : Slots tr bq G) {A a B b : Expr} (cA : Core.Check G.1 G.2 A Pr) (ca : Core.Check G.1 G.2 a A)
    (cB : Core.Check G.1 G.2 B Pr) (cb : Core.Check G.1 G.2 b B) (lA : A.lbr = 0) (la : a.lbr = 0)
    (lB : B.lbr = 0) (lb : b.lbr = 0) : Core.Check G.1 G.2 (heqE A a B b) Pr := by
  have hc : Core.Check G.1 G.2 (.const 173 [.zero]) (heqAt .zero) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.heqF (heqLevels .zero) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := Pr) (B := .pi (.bvar 0) (.pi Pr (.pi (.bvar 0) Pr))) hc cA lA (by decide)
    ⟨by simp [Expr.lbr,lA],by simp [Example.plug,Expr.lbr,lA,Pr]⟩
  have h2 := appCheck (Γ := G) (A := A) (B := .pi Pr (.pi (.bvar 0) Pr)) h1 ca la (by decide)
    ⟨by simp [Expr.lbr,lA,la],by simp [Example.plug,Expr.lbr,lA,la,Pr]⟩
  have h3 := appCheck (Γ := G) (A := Pr) (B := .pi (.bvar 0) Pr) h2 cB lB (by decide)
    ⟨by simp [Expr.lbr,lA,la,lB],by simp [Example.plug,Expr.lbr,lA,la,lB,Pr]⟩
  exact appCheck (Γ := G) (A := B) (B := Pr) h3 cb lb (by decide) ⟨by simp [Expr.lbr,lA,la,lB,lb],by simp [Example.plug,Expr.lbr,Pr]⟩


theorem plugSelf (xs : List Expr) : ∀ (e : Expr) (k : Nat), e.lbr ≤ k → Example.plug xs k e = e := by
  intro e
  induction e with
  | bvar i => intro k h; simp only [Expr.lbr] at h; simp [Example.plug,show i < k by omega]
  | app f a ihf iha =>
    intro k h; simp only [Expr.lbr] at h; have h' := Nat.max_le.mp h
    simp [Example.plug,ihf k h'.1,iha k h'.2]
  | lam a b iha ihb =>
    intro k h; simp only [Expr.lbr] at h; have h' := Nat.max_le.mp h
    simp [Example.plug,iha k h'.1,ihb (k+1) (by omega)]
  | pi a b iha ihb =>
    intro k h; simp only [Expr.lbr] at h; have h' := Nat.max_le.mp h
    simp [Example.plug,iha k h'.1,ihb (k+1) (by omega)]
  | letE t a b iht iha ihb =>
    intro k h; simp only [Expr.lbr] at h; have h' := Nat.max_le.mp h; have h'' := Nat.max_le.mp h'.2
    simp [Example.plug,iht k h'.1,iha k h''.1,ihb (k+1) (by omega)]
  | proj c i x ih => intro k h; simp only [Expr.lbr] at h; simp [Example.plug,ih k h]
  | _ => intros; simp [Example.plug]

theorem typeFE (s : Slots tr bq G) (w : Level) {C p : Expr} (cC : Core.Check G.1 G.2 C (.sort w))
    (cp : Core.Check G.1 G.2 p FalseC) (lC : C.lbr = 0) (lp : p.lbr = 0) :
    Core.Check G.1 G.2 (feE w C p) C := by
  have hc : Core.Check G.1 G.2 (.const 156 [w]) (feAt w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.falseElim (feLevels w) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort w) (B := .pi FalseC (.bvar 1)) hc cC lC (by decide)
    ⟨by simp [Expr.lbr,lC],by simp [Example.plug,Expr.lbr,lC,FalseC]⟩
  have h2 := appCheck (Γ := G) (A := FalseC) (B := C) h1 cp lp (by omega) ⟨by simp [Expr.lbr,lC,lp,FalseC],by rw [plugSelf _ _ _ (by omega)]; omega⟩
  rwa [plugSelf _ _ _ (by omega)] at h2

/-- `noConfusion_of_Nat` at `Nat`, `Nat.ctorIdx` and two naturals with an equation. -/
def ncResult (tr bq : Nat) (a b : Expr) : Expr :=
  apps (.const 18 [one]) [.lam (.const 15 []) Pr,FalseC,.const tr [],
    apps (.const bq []) [.app (.const 179 []) a,.app (.const 179 []) b]]

def ncAt (tr bq : Nat) : Expr := (.pi (.sort one) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.bvar 1) (.pi (.bvar 2) (.pi (.app (.app (.app (.const 170 [one]) (.bvar 3)) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.app (.const 18 [(.succ .zero)]) (.lam (.const 15 []) (.sort .zero))) (.const 153 [])) (.const tr [])) (.app (.app (.const bq []) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1)))))))))

private theorem ncLevels (tr bq : Nat) : LInstS (ncType tr bq) [one] (ncAt tr bq) := by
  unfold ncType ncAt; divLevels

theorem typeNc (s : Slots tr bq G) (d : Nat) {e : Expr}
    (ce : Core.Check G.1 G.2 e (eqN Z (.app S (.fvar d N)))) (le : e.lbr = 0) :
    Core.Check G.1 G.2 (ncE Z (.app S (.fvar d N)) e) (ncResult tr bq Z (.app S (.fvar d N))) := by
  have hc : Core.Check G.1 G.2 (.const 192 [one]) (ncAt tr bq) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.noConf (ncLevels tr bq) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := _) (B := _) hc (typeN s) rfl (by simp [Expr.lbr,Example.plug,N,Core.Families.Example.Natural.N,Z,Core.Families.Example.Natural.Z]) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := _) (B := _) h1 (constAt s.ctorIdx rfl rfl rfl) rfl
    (by simp [Expr.lbr,Example.plug,N,Core.Families.Example.Natural.N,Z,Core.Families.Example.Natural.Z]) ⟨rfl,rfl⟩
  have h3 := appCheck (Γ := G) (A := _) (B := _) h2 (typeZ s) rfl
    (by simp [Expr.lbr,Example.plug,N,Core.Families.Example.Natural.N,Z,Core.Families.Example.Natural.Z]) ⟨rfl,rfl⟩
  have h4 := appCheck (Γ := G) (A := _) (B := _) h3 (typeSucc s (baseFull (.check_fvar d N ⟨rfl,rfl⟩)) rfl) rfl
    (by simp [Expr.lbr,Example.plug,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Z,Core.Families.Example.Natural.Z]) ⟨rfl,rfl⟩
  have h5 := appCheck (Γ := G) (A := _) (B := _) h4 ce le
    (by simp [Expr.lbr,Example.plug,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Z,Core.Families.Example.Natural.Z])
    ⟨by simp [Expr.lbr,le,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Z,Core.Families.Example.Natural.Z],
     by simp [Example.plug,Expr.lbr,le,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Z,Core.Families.Example.Natural.Z]⟩
  exact h5



/-! ## Conversions -/

theorem shapePi (s : Slots tr bq G) (a b : Expr) : Core.Shape G.1 (.pi a b) :=
  .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial

theorem shapeNatLe (s : Slots tr bq G) (x y : Expr) : Core.Shape G.1 (natLe x y) :=
  .shape_const _ 65 [] [x,y] (IotaWitness.spine 65 [] [x,y]) s.leElim (fun h => (h s.leClass).elim)
    (fun h => by rw [s.leClass] at h; cases h)

/-- A reduct that is a pi converts back to its redex. -/
theorem piOfRed (s : Slots tr bq G) {e a b : Expr} (r : Core.Red G.1 G.2 e (.pi a b)) (le : e.lbr = 0)
    (lt : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 (.pi a b) e true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapePi s a b) ⟨le,lt,.inr rfl⟩)) ⟨lt,le,.inr rfl⟩)

/-- `x < y` and `x + 1 ≤ y` agree for a local `x`. -/
theorem ltEqLe (s : Slots tr bq G) (a : Nat) {y : Expr} (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (ltApp (.fvar a N) y) (natLe (.app S (.fvar a N)) y) true := by
  have red := baseFull (.red_trans _ _ _ (NatOrderUnfold.redLt s.ltUnfold (x := .fvar a N) (y := y) rfl ly)
    (NatOrderUnfold.redNatLt s.natLtValue s.natLtType s.natLtClass s.natLtElim a ly)
    ⟨by simp [Expr.lbr,ltApp,apps,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,NatOrderUnfold.natLeApp,ly,S,Core.Families.Example.Natural.S]⟩)
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeNatLe s _ _)
    ⟨by simp [Expr.lbr,ltApp,apps,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,natLe,ly,S,Core.Families.Example.Natural.S],.inr rfl⟩)



/-! ## The refutation of `y < 0` -/

def y0 : Expr := .fvar 0 N
def hzT : Expr := ltApp y0 Z
def hz : Expr := .fvar 5 hzT
def mm : Expr := .fvar 6 N
def tt : Expr := .fvar 7 (natLe (.app S y0) mm)

def refMotP : Expr :=
  .lam N (.lam (natLe (.app S y0) (.bvar 0))
    (.pi (eqN Z (.bvar 1)) (.pi (heqE hzT hz (natLe (.app S y0) (.bvar 2)) (.bvar 1)) FalseC)))

private theorem lbrY : y0.lbr = 0 := rfl

private theorem typeFalse (s : Slots tr bq G) : Core.Check G.1 G.2 FalseC Pr := constAt s.falseTy rfl rfl rfl

private theorem typeSy (s : Slots tr bq G) : Core.Check G.1 G.2 (.app S y0) N :=
  typeSucc s (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl

private theorem typeHz (s : Slots tr bq G) : Core.Check G.1 G.2 hz hzT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeHzT (s : Slots tr bq G) : Core.Check G.1 G.2 hzT Pr :=
  typeLt s (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (typeZ s) rfl rfl

private theorem checkRefMot (s : Slots tr bq G) :
    Core.Check G.1 G.2 refMotP (.pi N (.pi (natLe (.app S y0) (.bvar 0)) Pr)) := by
  have cm : Core.Check G.1 G.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ct : Core.Check G.1 G.2 tt (natLe (.app S y0) mm) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have heq := typeHeq s (typeHzT s) (typeHz s) (typeNatLe s (typeSy s) cm rfl rfl) ct rfl rfl
    (by simp [natLe,Expr.lbr,S,mm,y0,Core.Families.Example.Natural.S]) rfl
  have inner := piAt (Γ := G) (d := 8) (A := heqE hzT hz (natLe (.app S y0) mm) tt) (B := FalseC) heq (typeFalse s)
    (.limax_same _) (by simp [Expr.fvb,Example.bind,heqE,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
    (by simp [Expr.lbr,Example.bind,heqE,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
    (by simp [Example.plug,Example.bind,heqE,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
    (by simp [Expr.lbr,Example.bind,heqE,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
  have outer := piAt (Γ := G) (d := 8) (A := eqN Z mm)
    (B := .pi (heqE hzT hz (natLe (.app S y0) mm) tt) FalseC) (typeEq s (typeZ s) cm rfl rfl) inner
    (.limax_same _) (by simp [Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) (by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) (by simp [Example.plug,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) (by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := natLe (.app S y0) mm)
    (b := .pi (eqN Z mm) (.pi (heqE hzT hz (natLe (.app S y0) mm) (.bvar 1)) FalseC)) (T := Pr) (d := 7) (l := .zero)
    (typeNatLe s (typeSy s) cm rfl rfl) outer (by simp [Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) ⟨by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr],by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]⟩
    (by simp [agrees,Example.bind,Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) (by simp [Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
  exact lamCheck (Γ := G) (D := N)
    (b := .lam (natLe (.app S y0) (.bvar 0)) (.pi (eqN Z (.bvar 1)) (.pi (heqE hzT hz (natLe (.app S y0) (.bvar 2)) (.bvar 1)) FalseC)))
    (T := .pi (natLe (.app S y0) mm) Pr) (d := 6) (l := L) (typeN s) l1 (by simp [Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])
    ⟨by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr],by simp [Expr.lbr,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]⟩ (by simp [agrees,Example.bind,Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr]) (by simp [Expr.fvb,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Pr])

/-- The matcher's slots plus the one conversion that needs the arithmetic reductions:
`noConfusion_of_Nat` at `Nat.ctorIdx`, zero and the successor of a local yields `False`. It needs
the `Nat.ctorIdx` and `Nat.casesOn` deltas, the `Nat.rec` and `Bool.rec` iota rows and `red_nat_beq_less`. -/
structure Refute (tr bq : Nat) (G : Context) : Prop where
  base : Slots tr bq G
  ncFalse : ∀ i : Nat, Core.DefEq G.1 G.2 (ncResult tr bq Z (.app S (.fvar i N))) FalseC true

theorem typeFEc (s : Slots tr bq G) (w : Level) {C p A' : Expr} (cC : Core.Check G.1 G.2 C (.sort w))
    (cp : Core.Check G.1 G.2 p A') (conv : Core.DefEq G.1 G.2 A' FalseC true) (lC : C.lbr = 0) (lp : p.lbr = 0) :
    Core.Check G.1 G.2 (feE w C p) C := by
  have hc : Core.Check G.1 G.2 (.const 156 [w]) (feAt w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.falseElim (feLevels w) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort w) (B := .pi FalseC (.bvar 1)) hc cC lC (by decide)
    ⟨by simp [Expr.lbr,lC],by simp [Example.plug,Expr.lbr,lC,FalseC]⟩
  have h2 := appCheckC (Γ := G) (A := FalseC) (A' := A') (B := C) h1 cp (fun _ => conv) lp (by omega)
    ⟨by simp [Expr.lbr,lC,lp,FalseC],by rw [plugSelf _ _ _ (by omega)]; omega⟩
  rwa [plugSelf _ _ _ (by omega)] at h2


def reflGoalP : Expr :=
  .pi (heqE hzT hz (natLe (.app S y0) (.app S y0)) (.app (.const 66 []) (.app S y0))) FalseC
def reflCaseP : Expr := .lam (eqN Z (.app S y0)) (feE .zero reflGoalP (ncE Z (.app S y0) (.bvar 0)))
def e6 : Expr := .fvar 6 (eqN Z (.app S y0))

private theorem typeReflRef (s : Slots tr bq G) :
    Core.Check G.1 G.2 (.app (.const 66 []) (.app S y0)) (natLe (.app S y0) (.app S y0)) :=
  appCheck (Γ := G) (A := N) (B := natLe (.bvar 0) (.bvar 0)) (constAt s.leRefl rfl rfl rfl) (typeSy s) rfl
    (by simp [natLe,Expr.lbr]) ⟨by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Example.plug,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩

private theorem checkReflGoal (s : Slots tr bq G) : Core.Check G.1 G.2 reflGoalP Pr := by
  have heq := typeHeq s (typeHzT s) (typeHz s) (typeNatLe s (typeSy s) (typeSy s) rfl rfl) (typeReflRef s) rfl rfl
    (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])
  exact piAt (Γ := G) (d := 6) (A := heqE hzT hz (natLe (.app S y0) (.app S y0)) (.app (.const 66 []) (.app S y0)))
    (B := FalseC) heq (typeFalse s) (.limax_same _) (by simp [Expr.fvb,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind])
    (by simp [Expr.lbr,Example.plug,Example.bind,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind])

private theorem checkReflCase (m : Refute tr bq G) :
    Core.Check G.1 G.2 reflCaseP (.pi (eqN Z (.app S y0)) reflGoalP) := by
  let s := m.base
  have ce : Core.Check G.1 G.2 e6 (eqN Z (.app S y0)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc := typeNc s 0 ce rfl
  have fe := typeFEc s .zero (checkReflGoal s) nc (m.ncFalse 0) (by simp [Expr.lbr,reflGoalP,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,e6,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,ncE])
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := eqN Z (.app S y0)) (b := feE .zero reflGoalP (ncE Z (.app S y0) (.bvar 0)))
    (T := reflGoalP) (d := 6) (l := .zero) (typeEq s (typeZ s) (typeSy s) rfl rfl) fe
    (by simp [Expr.fvb,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,feE,ncE,reflGoalP,apps]) ⟨by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,feE,ncE,reflGoalP,apps],by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,feE,ncE,reflGoalP,apps,Example.bind]⟩
    (by simp [agrees,Example.bind,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,feE,ncE,reflGoalP,apps]) (by simp [Expr.fvb,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,feE,ncE,reflGoalP,apps,Example.bind])


def stepGoalP : Expr :=
  .pi (heqE hzT hz (natLe (.app S y0) (.app S mm)) (apps (.const 67 []) [.app S y0,mm,tt])) FalseC
def e8 : Expr := .fvar 8 (eqN Z (.app S mm))

private theorem typeStepRef (s : Slots tr bq G) :
    Core.Check G.1 G.2 (apps (.const 67 []) [.app S y0,mm,tt]) (natLe (.app S y0) (.app S mm)) := by
  have cm : Core.Check G.1 G.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ct : Core.Check G.1 G.2 tt (natLe (.app S y0) mm) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := N) (B := .pi N (.pi (NatLeFamily.leAt (.bvar 1) (.bvar 0))
    (NatLeFamily.leAt (.bvar 2) (.app S (.bvar 1))))) (constAt s.leStep rfl rfl rfl) (typeSy s) rfl
    (by simp [NatLeFamily.leAt,NatLeFamily.F,Expr.lbr,N,S,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S]) ⟨by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Example.plug,Example.bind,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,NatLeFamily.leAt,NatLeFamily.F]⟩
  have h2 := appCheck (Γ := G) (A := N) (B := .pi (NatLeFamily.leAt (.app S y0) (.bvar 0))
    (NatLeFamily.leAt (.app S y0) (.app S (.bvar 1)))) h1 cm rfl
    (by simp [NatLeFamily.leAt,NatLeFamily.F,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Example.plug,Example.bind,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,NatLeFamily.leAt,NatLeFamily.F]⟩
  exact appCheck (Γ := G) (A := NatLeFamily.leAt (.app S y0) mm) (B := NatLeFamily.leAt (.app S y0) (.app S mm)) h2 ct rfl
    (by simp [NatLeFamily.leAt,NatLeFamily.F,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,NatLeFamily.leAt,NatLeFamily.F],by simp [Example.plug,Example.bind,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,NatLeFamily.leAt,NatLeFamily.F]⟩

private theorem checkStepGoal (s : Slots tr bq G) : Core.Check G.1 G.2 stepGoalP Pr := by
  have cm : Core.Check G.1 G.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have heq := typeHeq s (typeHzT s) (typeHz s) (typeNatLe s (typeSy s) (typeSucc s cm rfl) rfl rfl) (typeStepRef s) rfl rfl
    (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])
  exact piAt (Γ := G) (d := 8) (A := heqE hzT hz (natLe (.app S y0) (.app S mm)) (apps (.const 67 []) [.app S y0,mm,tt]))
    (B := FalseC) heq (typeFalse s) (.limax_same _) (by simp [Expr.fvb,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind])
    (by simp [Example.plug,Example.bind,Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,Example.bind])


def stepGoalB (m t : Expr) : Expr :=
  .pi (heqE hzT hz (natLe (.app S y0) (.app S m)) (apps (.const 67 []) [.app S y0,m,t])) FalseC
def stepCaseP : Expr :=
  .lam N (.lam (natLe (.app S y0) (.bvar 0)) (.lam (eqN Z (.app S (.bvar 1)))
    (feE .zero (stepGoalB (.bvar 2) (.bvar 1)) (ncE Z (.app S (.bvar 2)) (.bvar 0)))))

private theorem checkStepCase (m : Refute tr bq G) :
    Core.Check G.1 G.2 stepCaseP
      (.pi N (.pi (natLe (.app S y0) (.bvar 0)) (.pi (eqN Z (.app S (.bvar 1))) (stepGoalB (.bvar 2) (.bvar 1))))) := by
  let s := m.base
  have cm : Core.Check G.1 G.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ce : Core.Check G.1 G.2 e8 (eqN Z (.app S mm)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc := typeNc s 6 ce rfl
  have fe := typeFEc s .zero (checkStepGoal s) nc (m.ncFalse 6) (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])
  have l2 := lamCheck (Γ := G) (D := eqN Z (.app S mm))
    (b := feE .zero stepGoalP (ncE Z (.app S mm) (.bvar 0)))
    (T := stepGoalP) (d := 8) (l := .zero) (typeEq s (typeZ s) (typeSucc s cm rfl) rfl rfl) fe
    (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])
  have l1 := lamCheck (Γ := G) (D := natLe (.app S y0) mm)
    (b := .lam (eqN Z (.app S mm)) (feE .zero (stepGoalB mm (.bvar 1)) (ncE Z (.app S mm) (.bvar 0))))
    (T := .pi (eqN Z (.app S mm)) stepGoalP) (d := 7) (l := .zero)
    (typeNatLe s (typeSy s) cm rfl rfl) l2
    (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])
  exact lamCheck (Γ := G) (D := N)
    (b := .lam (natLe (.app S y0) (.bvar 0)) (.lam (eqN Z (.app S (.bvar 1)))
      (feE .zero (stepGoalB (.bvar 2) (.bvar 1)) (ncE Z (.app S (.bvar 2)) (.bvar 0)))))
    (T := .pi (natLe (.app S y0) mm) (.pi (eqN Z (.app S mm)) (stepGoalB mm (.bvar 1)))) (d := 6) (l := L) (typeN s) l1
    (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z])


def eqReflAt (w : Level) : Expr :=
  .pi (.sort w) (.pi (.bvar 0) (.app (.app (.app (.const 170 [w]) (.bvar 1)) (.bvar 0)) (.bvar 0)))
def heqReflAt (w : Level) : Expr :=
  .pi (.sort w) (.pi (.bvar 0) (.app (.app (.app (.app (.const 173 [w]) (.bvar 1)) (.bvar 0)) (.bvar 1)) (.bvar 0)))
private theorem eqReflLevels (w : Level) : LInstS eqReflType [w] (eqReflAt w) := by
  unfold eqReflType eqReflAt; divLevels
private theorem heqReflLevels (w : Level) : LInstS heqReflType [w] (heqReflAt w) := by
  unfold heqReflType heqReflAt; divLevels

theorem appCheckR {f x A A' B T : Expr} {Γ : Context} (fn : Core.Check Γ.1 Γ.2 f T) (hr : Core.Red Γ.1 Γ.2 T (.pi A B))
    (arg : Core.Check Γ.1 Γ.2 x A') (conv : A' ≠ A → Core.DefEq Γ.1 Γ.2 A' A true) (bx : x.lbr = 0) (bb : B.lbr ≤ 1)
    (cl : closedPair (.app f x) (plug [x] 0 B)) : Core.Check Γ.1 Γ.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inr hr) arg conv (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem redMot2 {e t : Expr} (h : Recursive.betaChain 2 e = some t) (hl : t.lbr = 0) :
    Core.Red G.1 G.2 e t := Recursive.betaChainRow (s := G.1) (ds := G.2) (k := 1) h hl

theorem typeEqRefl (s : Slots tr bq G) :
    Core.Check G.1 G.2 (.app (.app (.const 171 [one]) N) Z) (eqN Z Z) := by
  have hc : Core.Check G.1 G.2 (.const 171 [one]) (eqReflAt one) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.eqR (eqReflLevels one) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort one) (B := .pi (.bvar 0) (.app (.app (.app (.const 170 [one]) (.bvar 1)) (.bvar 0)) (.bvar 0))) hc (typeN s) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := eqN (.bvar 0) (.bvar 0)) h1 (typeZ s) rfl
    (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩

theorem typeHeqRefl (s : Slots tr bq G) :
    Core.Check G.1 G.2 (.app (.app (.const 174 [.zero]) hzT) hz) (heqE hzT hz hzT hz) := by
  have hc : Core.Check G.1 G.2 (.const 174 [.zero]) (heqReflAt .zero) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.heqR (heqReflLevels .zero) ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := Pr) (B := .pi (.bvar 0) (.app (.app (.app (.app (.const 173 [.zero]) (.bvar 1)) (.bvar 0)) (.bvar 1)) (.bvar 0))) hc (typeHzT s) rfl
    (by decide) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩
  exact appCheck (Γ := G) (A := hzT) (B := heqE hzT (.bvar 0) hzT (.bvar 0)) h1 (typeHz s) rfl
    (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]⟩

private theorem shapeHeq (s : Slots tr bq G) (xs : List Expr) : Core.Shape G.1 (apps (.const 173 [.zero]) xs) :=
  .shape_const _ 173 [.zero] xs (IotaWitness.spine 173 [.zero] xs) s.heqElim (fun h => (h s.heqClass).elim)
    (fun h => by rw [s.heqClass] at h; cases h)

theorem convHeq (s : Slots tr bq G) :
    Core.DefEq G.1 G.2 (heqE hzT hz hzT hz) (heqE hzT hz (natLe (.app S y0) Z) hz) true := by
  have inner : Core.DefEq G.1 G.2 (apps (.const 173 [.zero]) [hzT,hz,hzT]) (apps (.const 173 [.zero]) [hzT,hz,natLe (.app S y0) Z]) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => ltEqLe s 0 (y := Z) rfl)
      (shapeHeq s [hzT,hz,hzT]) (shapeHeq s [hzT,hz,natLe (.app S y0) Z]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],.inr rfl⟩)
  exact baseFull (.defeq_app _ _ _ _ true true (fun _ => inner) (fun h => (h rfl).elim)
    (shapeHeq s [hzT,hz,hzT,hz]) (shapeHeq s [hzT,hz,natLe (.app S y0) Z,hz]) ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,heqE,eqN,hzT,hz,ltApp,apps,natLe,S,mm,tt,y0,FalseC,N,Z,Pr,e8,stepGoalP,stepGoalB,feE,ncE,reflGoalP,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z],.inr rfl⟩)

theorem convRefl (s : Slots tr bq G) :
    Core.DefEq G.1 G.2 (.pi (eqN Z (.app S y0)) reflGoalP)
      (.app (.app refMotP (.app S y0)) (.app (.const 66 []) (.app S y0))) true :=
  piOfRed s (redMot2 rfl rfl) rfl rfl


theorem convStep (s : Slots tr bq G) :
    Core.DefEq G.1 G.2
      (.pi N (.pi (natLe (.app S y0) (.bvar 0)) (.pi (eqN Z (.app S (.bvar 1))) (stepGoalB (.bvar 2) (.bvar 1)))))
      (.pi N (.pi (natLe (.app S y0) (.bvar 0))
        (.app (.app refMotP (.app S (.bvar 1))) (apps (.const 67 []) [.app S y0,.bvar 1,.bvar 0])))) true := by
  apply piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piOfRed s (redMot2 rfl rfl) rfl rfl

theorem convFin (s : Slots tr bq G) :
    Core.DefEq G.1 G.2 (.pi (eqN Z Z) (.pi (heqE hzT hz (natLe (.app S y0) Z) hz) FalseC))
      (.app (.app refMotP Z) hz) true :=
  piOfRed s (redMot2 rfl rfl) rfl rfl


def refuteP : Expr :=
  apps (.const 69 []) [.app S y0,refMotP,Z,hz,reflCaseP,stepCaseP,
    .app (.app (.const 171 [one]) N) Z,.app (.app (.const 174 [.zero]) hzT) hz]

theorem checkRefute (m : Refute tr bq G) : Core.Check G.1 G.2 refuteP FalseC := by
  let s := m.base
  have c0 : Core.Check G.1 G.2 (.const 69 []) NatLeFamily.casesType := constAt s.leCases rfl rfl rfl
  have c1 := appCheck (Γ := G) (A := _) (B := _) c0 (typeSy s) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := _) (B := _) c1 (checkRefMot s) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := _) (B := _) c2 (typeZ s) rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheckC (Γ := G) (A := _) (A' := hzT) (B := _) c3 (typeHz s) (fun _ => ltEqLe s 0 (y := Z) rfl) rfl
    (by decide) ⟨by decide,by decide⟩
  have c5 := appCheckC (Γ := G) (A := _) (A' := _) (B := _) c4 (checkReflCase m) (fun _ => convRefl s) rfl
    (by decide) ⟨by decide,by decide⟩
  have c6 := appCheckC (Γ := G) (A := _) (A' := _) (B := _) c5 (checkStepCase m) (fun _ => convStep s) rfl
    (by decide) ⟨by decide,by decide⟩
  have c7 := appCheckR (Γ := G) (A := eqN Z Z) (A' := eqN Z Z)
    (B := .pi (heqE hzT hz (natLe (.app S y0) Z) hz) FalseC) c6
    (redMot2 (t := .pi (eqN Z Z) (.pi (heqE hzT hz (natLe (.app S y0) Z) hz) FalseC)) rfl rfl)
    (typeEqRefl s) (fun h => (h rfl).elim) rfl
    (by decide) ⟨by decide,by decide⟩
  have c8 := appCheckC (Γ := G) (A := _) (A' := _) (B := FalseC) c7 (typeHeqRefl s) (fun _ => convHeq s) rfl
    (by decide) ⟨by decide,by decide⟩
  rwa [plugSelf _ _ _ (by decide)] at c8


/-! ## The matcher body -/

def MT : Expr := .pi N (.pi (ltApp y0 (.bvar 0)) (.sort u))
def Mf : Expr := .fvar 1 MT
def xx : Expr := .fvar 2 N
def hh : Expr := .fvar 3 (ltApp y0 xx)
def AT : Expr := .pi N (.pi (ltApp y0 (.app S (.bvar 0))) (.app (.app Mf (.app S (.bvar 1))) (.bvar 0)))
def altF : Expr := .fvar 4 AT

def caseMotiveP : Expr := .lam N (.pi (ltApp y0 (.bvar 0)) (.app (.app Mf (.bvar 1)) (.bvar 0)))
def refuteO : Expr := plug [y0] 5 refute
def zeroCaseP : Expr := .lam (ltApp y0 Z) (feE u (.app (.app Mf Z) (.bvar 0)) refuteO)
def succCaseP : Expr :=
  .lam N (.lam (ltApp y0 (.app S (.bvar 0))) (.app (.app altF (.bvar 1)) (.bvar 0)))

example : plug [hz] 0 refuteO = refuteP := rfl
example : plug [hz] 0 (feE u (.app (.app Mf Z) (.bvar 0)) refuteO) = feE u (.app (.app Mf Z) hz) refuteP := rfl


private theorem typeY (s : Slots tr bq G) : Core.Check G.1 G.2 y0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeMf : Core.Check G.1 G.2 Mf MT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem redMot1 {e t : Expr} (h : Recursive.betaChain 1 e = some t) (hl : t.lbr = 0) :
    Core.Red G.1 G.2 e t := Recursive.betaChainRow (s := G.1) (ds := G.2) (k := 0) h hl

theorem typeMfAt (s : Slots tr bq G) {n h : Expr} (cn : Core.Check G.1 G.2 n N) (ln : n.lbr = 0)
    (ch : Core.Check G.1 G.2 h (ltApp y0 n)) (lh : h.lbr = 0) :
    Core.Check G.1 G.2 (.app (.app Mf n) h) (.sort u) := by
  have h1 := appCheck (Γ := G) (A := N) (B := .pi (ltApp y0 (.bvar 0)) (.sort u)) typeMf cn ln (by decide)
    ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,ln],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,ln]⟩
  exact appCheck (Γ := G) (A := ltApp y0 n) (B := .sort u) h1 ch lh (by decide)
    ⟨by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,ln,lh],by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,ln,lh]⟩

private theorem checkCaseMotive (s : Slots tr bq G) : Core.Check G.1 G.2 caseMotiveP (.pi N (.sort u)) := by
  have cn : Core.Check G.1 G.2 (.fvar 6 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have chh : Core.Check G.1 G.2 (.fvar 7 (ltApp y0 (.fvar 6 N))) (ltApp y0 (.fvar 6 N)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cod := typeMfAt s cn rfl chh rfl
  have dom := typeLt s (typeY s) cn rfl rfl
  have pi1 := piAt (Γ := G) (d := 7) (A := ltApp y0 (.fvar 6 N)) (B := .app (.app Mf (.fvar 6 N)) (.fvar 7 (ltApp y0 (.fvar 6 N))))
    dom cod (.limax_zero_l _) (by decide) (by decide) rfl (by decide)
  exact lamCheck (Γ := G) (D := N) (b := .pi (ltApp y0 (.bvar 0)) (.app (.app Mf (.bvar 1)) (.bvar 0)))
    (T := .sort u) (d := 6) (l := L) (typeN s) pi1 (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)

private theorem convZero (s : Slots tr bq G) :
    Core.DefEq G.1 G.2 (.pi (ltApp y0 Z) (.app (.app Mf Z) (.bvar 0))) (.app caseMotiveP Z) true :=
  piOfRed s (redMot1 rfl rfl) rfl rfl

private theorem convSucc (s : Slots tr bq G) :
    Core.DefEq G.1 G.2 (.pi N (.pi (ltApp y0 (.app S (.bvar 0))) (.app (.app Mf (.app S (.bvar 1))) (.bvar 0))))
      (.pi N (.app caseMotiveP (.app S (.bvar 0)))) true := by
  apply piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piOfRed s (redMot1 rfl rfl) rfl rfl

private theorem checkZero (m : Refute tr bq G) :
    Core.Check G.1 G.2 zeroCaseP (.pi (ltApp y0 Z) (.app (.app Mf Z) (.bvar 0))) := by
  let s := m.base
  have cC := typeMfAt s (typeZ s) rfl (typeHz s) rfl
  have body := typeFE s u cC (checkRefute m) rfl rfl
  exact lamCheck (Γ := G) (D := ltApp y0 Z) (b := feE u (.app (.app Mf Z) (.bvar 0)) refuteO)
    (T := .app (.app Mf Z) hz) (d := 5) (l := .zero) (typeLt s (typeY s) (typeZ s) rfl rfl) body
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z,hz,hzT]) (by decide)

private theorem checkSucc (s : Slots tr bq G) :
    Core.Check G.1 G.2 succCaseP
      (.pi N (.pi (ltApp y0 (.app S (.bvar 0))) (.app (.app Mf (.app S (.bvar 1))) (.bvar 0)))) := by
  have cn : Core.Check G.1 G.2 (.fvar 6 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cSn := typeSucc s cn rfl
  have chh : Core.Check G.1 G.2 (.fvar 7 (ltApp y0 (.app S (.fvar 6 N)))) (ltApp y0 (.app S (.fvar 6 N))) :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := G) (A := N) (B := .pi (ltApp y0 (.app S (.bvar 0))) (.app (.app Mf (.app S (.bvar 1))) (.bvar 0)))
    (baseFull (.check_fvar 4 AT ⟨rfl,rfl⟩)) cn rfl (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := ltApp y0 (.app S (.fvar 6 N))) (B := .app (.app Mf (.app S (.fvar 6 N))) (.bvar 0))
    a1 chh rfl (by decide) ⟨by decide,by decide⟩
  have l2 := lamCheck (Γ := G) (D := ltApp y0 (.app S (.fvar 6 N)))
    (b := .app (.app altF (.fvar 6 N)) (.bvar 0)) (T := .app (.app Mf (.app S (.fvar 6 N))) (.fvar 7 (ltApp y0 (.app S (.fvar 6 N)))))
    (d := 7) (l := .zero) (typeLt s (typeY s) cSn rfl rfl) a2 (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)
  exact lamCheck (Γ := G) (D := N) (b := .lam (ltApp y0 (.app S (.bvar 0))) (.app (.app altF (.bvar 1)) (.bvar 0)))
    (T := .pi (ltApp y0 (.app S (.fvar 6 N))) (.app (.app Mf (.app S (.fvar 6 N))) (.bvar 0))) (d := 6) (l := L)
    (typeN s) l2 (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)


theorem checkMT (s : Slots tr bq G) : Core.Check G.1 G.2 MT (.sort (.max one (.succ u))) := by
  have cn : Core.Check G.1 G.2 (.fvar 6 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have dom := typeLt s (typeY s) cn rfl rfl
  have inner := piAt (Γ := G) (d := 7) (A := ltApp y0 (.fvar 6 N)) (B := .sort u) dom
    (baseFull (.check_sort u ⟨rfl,rfl⟩)) (.limax_zero_l _) (by decide) (by decide) rfl (by decide)
  exact piAt (Γ := G) (d := 6) (A := N) (B := .pi (ltApp y0 (.fvar 6 N)) (.sort u)) (typeN s) inner
    (by familyImaxFact) (by decide) (by decide) rfl (by decide)

theorem checkAT (s : Slots tr bq G) : Core.Check G.1 G.2 AT (.sort u) := by
  have cn : Core.Check G.1 G.2 (.fvar 6 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cSn := typeSucc s cn rfl
  have chh : Core.Check G.1 G.2 (.fvar 7 (ltApp y0 (.app S (.fvar 6 N)))) (ltApp y0 (.app S (.fvar 6 N))) :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cod := typeMfAt s cSn rfl chh rfl
  have dom := typeLt s (typeY s) cSn rfl rfl
  have inner := piAt (Γ := G) (d := 7) (A := ltApp y0 (.app S (.fvar 6 N)))
    (B := .app (.app Mf (.app S (.fvar 6 N))) (.fvar 7 (ltApp y0 (.app S (.fvar 6 N))))) dom cod
    (.limax_zero_l _) (by decide) (by decide) rfl (by decide)
  exact piAt (Γ := G) (d := 6) (A := N) (B := .pi (ltApp y0 (.app S (.fvar 6 N))) (.app (.app Mf (.app S (.fvar 6 N))) (.bvar 0)))
    (typeN s) inner (.limax_one_l _ rfl) (by decide) (by decide) rfl (by decide)

theorem checkBody (m : Refute tr bq G) :
    Core.Check G.1 G.2 (.app (casesE caseMotiveP xx zeroCaseP succCaseP) hh) (.app (.app Mf xx) hh) := by
  let s := m.base
  have cx : Core.Check G.1 G.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have chh : Core.Check G.1 G.2 hh (ltApp y0 xx) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c0 : Core.Check G.1 G.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := _) (B := _) c0 (checkCaseMotive s) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := _) (B := _) c1 cx rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheckC (Γ := G) (A := _) (A' := .pi (ltApp y0 Z) (.app (.app Mf Z) (.bvar 0))) (B := _) c2 (checkZero m)
    (fun _ => convZero s) rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheckC (Γ := G) (A := _)
    (A' := .pi N (.pi (ltApp y0 (.app S (.bvar 0))) (.app (.app Mf (.app S (.bvar 1))) (.bvar 0)))) (B := _) c3 (checkSucc s)
    (fun _ => convSucc s) rfl (by decide) ⟨by decide,by decide⟩
  exact appCheckR (Γ := G) (A := ltApp y0 xx) (A' := ltApp y0 xx) (B := .app (.app Mf xx) (.bvar 0)) c4
    (redMot1 (t := .pi (ltApp y0 xx) (.app (.app Mf xx) (.bvar 0))) rfl rfl) chh (fun h => (h rfl).elim) rfl
    (by decide) ⟨by decide,by decide⟩


def unlam : Expr → Expr | .lam _ b => b | e => e
def undom : Expr → Expr | .lam a _ => a | e => e
def unpi : Expr → Expr | .pi _ b => b | e => e
def undpi : Expr → Expr | .pi a _ => a | e => e

def V1 : Expr := plug [.fvar 0 (undom matchValue)] 0 (unlam matchValue)
def V2 : Expr := plug [.fvar 1 (undom V1)] 0 (unlam V1)
def V3 : Expr := plug [.fvar 2 (undom V2)] 0 (unlam V2)
def V4 : Expr := plug [.fvar 3 (undom V3)] 0 (unlam V3)
def V5 : Expr := plug [.fvar 4 (undom V4)] 0 (unlam V4)
def W1 : Expr := plug [.fvar 0 (undpi matchType)] 0 (unpi matchType)
def W2 : Expr := plug [.fvar 1 (undpi W1)] 0 (unpi W1)
def W3 : Expr := plug [.fvar 2 (undpi W2)] 0 (unpi W2)
def W4 : Expr := plug [.fvar 3 (undpi W3)] 0 (unpi W3)
def W5 : Expr := plug [.fvar 4 (undpi W4)] 0 (unpi W4)

example : undom matchValue = N := rfl
example : undom V1 = MT := rfl
example : undom V2 = N := rfl
example : undom V3 = ltApp y0 xx := rfl
example : undom V4 = AT := rfl
example : V5 = .app (casesE caseMotiveP xx zeroCaseP succCaseP) hh := rfl
example : W5 = .app (.app Mf xx) hh := rfl


theorem checkMatchValue (m : Refute tr bq G) : Core.Check G.1 G.2 matchValue matchType := by
  let s := m.base
  have body : Core.Check G.1 G.2 V5 W5 := checkBody m
  have l5 := lamCheck (Γ := G) (D := undom V4) (b := unlam V4) (T := W5) (d := 4) (l := u) (checkAT s) body
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,V1,V2,V3,V4,V5,W1,W2,W3,W4,W5,unlam,undom,unpi,undpi,matchValue,matchType,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)
  have l4 := lamCheck (Γ := G) (D := undom V3) (b := unlam V3) (T := W4) (d := 3) (l := .zero)
    (typeLt s (typeY s) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl) l5
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,V1,V2,V3,V4,V5,W1,W2,W3,W4,W5,unlam,undom,unpi,undpi,matchValue,matchType,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)
  have l3 := lamCheck (Γ := G) (D := undom V2) (b := unlam V2) (T := W3) (d := 2) (l := L) (typeN s) l4
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,V1,V2,V3,V4,V5,W1,W2,W3,W4,W5,unlam,undom,unpi,undpi,matchValue,matchType,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)
  have l2 := lamCheck (Γ := G) (D := undom V1) (b := unlam V1) (T := W2) (d := 1) (l := .max one (.succ u)) (checkMT s) l3
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,V1,V2,V3,V4,V5,W1,W2,W3,W4,W5,unlam,undom,unpi,undpi,matchValue,matchType,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)
  exact lamCheck (Γ := G) (D := undom matchValue) (b := unlam matchValue) (T := W1) (d := 0) (l := L) (typeN s) l2
    (by decide) ⟨by decide,by decide⟩ (by simp [Expr.lbr,Expr.fvb,Example.bind,Example.plug,agrees,ltApp,apps,y0,Mf,MT,xx,hh,AT,altF,N,Z,S,u,Pr,V1,V2,V3,V4,V5,W1,W2,W3,W4,W5,unlam,undom,unpi,undpi,matchValue,matchType,Core.Families.Example.Natural.N,Core.Families.Example.Natural.S,Core.Families.Example.Natural.Z]) (by decide)


/-- The sort `Nat.div.go.match_1`'s type lives in. -/
def matchSort : Level := .imax (.max one (.succ u)) u

theorem formedMatch (s : Slots tr bq G) : HasSort G matchType matchSort := by
  have f5 : Core.Check G.1 G.2 W5 (.sort u) :=
    typeMfAt s (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have p5 := piAt (Γ := G) (d := 4) (A := undpi W4) (B := W5) (checkAT s) f5 (.limax_same _)
    (by decide) (by decide) rfl (by decide)
  have p4 := piAt (Γ := G) (d := 3) (A := undpi W3) (B := W4)
    (typeLt s (typeY s) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl) p5 (.limax_zero_l _)
    (by decide) (by decide) rfl (by decide)
  have p3 := piAt (Γ := G) (d := 2) (A := N) (B := W3) (typeN s) p4 (.limax_one_l _ rfl)
    (by decide) (by decide) rfl (by decide)
  have p2 := piAt (Γ := G) (d := 1) (A := undpi W1) (B := W2) (checkMT s) p3 (by familyImaxFact)
    (by decide) (by decide) rfl (by decide)
  have p1 := piAt (Γ := G) (d := 0) (A := N) (B := W1) (typeN s) p2 (.limax_one_l _ rfl)
    (by decide) (by decide) rfl (by decide)
  exact ⟨_,p1,.inl rfl⟩

theorem matchStep {auth : Point → Prop} (m : Refute tr bq G) (fresh : Fresh G 184) (matched : auth matchPoint) :
    PointStep auth G matchPoint (publishPoint G matchPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ matchSort (formedMatch m.base) ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,matchType,checkMatchValue m,.inl rfl⟩

end Typing

end VLean.TermAdmission.NatDivMatch
