/- Nat.beq.match_1: nested Nat.casesOn on both arguments with four alternatives. The first
alternative takes a Unit, so its typing is generic over the two Unit slots. -/
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBeqMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS u mTy sBody casesType fixedConst)
open NatAddWitnessCases.MatchOne (moTy piDefEq appCheckC casesLevels)

variable {Γ : Context}

/-- `Unit` and `Unit.unit` at their slots. -/
def Un : Expr := .const 22 []
def UU : Expr := .const 23 []

/-- The typing of the two Unit slots the match needs. -/
structure UnitSlots (G : Context) : Prop where
  ty : G.1.constType 22 0 (.sort L) 0
  unit : G.1.constType 23 0 Un 0

theorem checkUn (s : UnitSlots Γ) : Core.Check Γ.1 Γ.2 Un (.sort L) := fixedConst s.ty rfl rfl rfl
theorem checkUU (s : UnitSlots Γ) : Core.Check Γ.1 Γ.2 UU Un := fixedConst s.unit rfl rfl rfl

def h1T : Expr := .pi Un (.app (.app (.bvar 3) Z) Z)
def h2T : Expr := .pi N (.app (.app (.bvar 4) Z) (.app S (.bvar 0)))
def h3T : Expr := .pi N (.app (.app (.bvar 5) (.app S (.bvar 0))) Z)
def h4T : Expr := .pi N (.pi N (.app (.app (.bvar 7) (.app S (.bvar 1))) (.app S (.bvar 0))))

/-- `Nat.beq.match_1`'s type. -/
def matchType : Expr :=
  .pi moTy (.pi N (.pi N (.pi h1T (.pi h2T (.pi h3T (.pi h4T (.app (.app (.bvar 6) (.bvar 5)) (.bvar 4))))))))

def cs (m x z s : Expr) : Expr := .app (.app (.app (.app (.const 11 [u]) m) x) z) s

/-- `Nat.beq.match_1`'s value: `Nat.casesOn` on the first argument, then on the second in each branch. -/
def matchValue : Expr :=
  .lam moTy (.lam N (.lam N (.lam h1T (.lam h2T (.lam h3T (.lam h4T
    (cs (.lam N (.app (.app (.bvar 7) (.bvar 0)) (.bvar 5))) (.bvar 5)
      (cs (.lam N (.app (.app (.bvar 7) Z) (.bvar 0))) (.bvar 4) (.app (.bvar 3) UU)
        (.lam N (.app (.bvar 3) (.bvar 0))))
      (.lam N (cs (.lam N (.app (.app (.bvar 8) (.app S (.bvar 1))) (.bvar 0))) (.bvar 5)
        (.app (.bvar 2) (.bvar 0)) (.lam N (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))))))))

def mo : Expr := .fvar 0 moTy
def xx : Expr := .fvar 1 N
def yy : Expr := .fvar 2 N
def h1T' : Expr := .pi Un (.app (.app mo Z) Z)
def h2T' : Expr := .pi N (.app (.app mo Z) (.app S (.bvar 0)))
def h3T' : Expr := .pi N (.app (.app mo (.app S (.bvar 0))) Z)
def h4T' : Expr := .pi N (.pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0))))
def h1 : Expr := .fvar 3 h1T'
def h2 : Expr := .fvar 4 h2T'
def h3 : Expr := .fvar 5 h3T'
def h4 : Expr := .fvar 6 h4T'
def nn : Expr := .fvar 7 N
def motive1 : Expr := .lam N (.app (.app mo (.bvar 0)) yy)
def motive0 : Expr := .lam N (.app (.app mo Z) (.bvar 0))
def motive2 : Expr := .lam N (.app (.app mo (.app S nn)) (.bvar 0))
def M2b : Expr := .lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))
def branch0 : Expr := .lam N (.app h2 (.bvar 0))
def branch2 : Expr := .lam N (.app (.app h4 nn) (.bvar 0))
def zeroInner : Expr := cs motive0 yy (.app h1 UU) branch0
def inner : Expr := cs motive2 yy (.app h3 nn) branch2
def outerSucc : Expr :=
  .lam N (cs (.lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))) yy (.app h3 (.bvar 0))
    (.lam N (.app (.app h4 (.bvar 1)) (.bvar 0))))

theorem betaStep1 {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive1 x) (.app (.app mo x) yy) :=
  Recursive.beta lc (a := N) (b := .app (.app mo (.bvar 0)) yy) (by decide)
    ⟨by simp [Expr.lbr,motive1,mo,yy,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,yy,lc]⟩

theorem betaStep0 {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive0 x) (.app (.app mo Z) x) :=
  Recursive.beta lc (a := N) (b := .app (.app mo Z) (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,motive0,mo,Z,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,Z,lc]⟩

theorem betaStep2 {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive2 x) (.app (.app mo (.app S nn)) x) :=
  Recursive.beta lc (a := N) (b := .app (.app mo (.app S nn)) (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,motive2,mo,nn,S,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,nn,S,lc]⟩

theorem fromMotive1 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive1 x) (.app (.app mo x) yy) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep1 lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [x,yy] (.spine_app _ _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive1,mo,yy,N,lc],by simp [Expr.lbr,mo,yy,lc],.inr rfl⟩)

theorem toMotive1 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo x) yy) (.app motive1 x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive1 lc)
    ⟨by simp [Expr.lbr,mo,yy,lc],by simp [Expr.lbr,motive1,mo,yy,N,lc],.inr rfl⟩)

theorem fromMotive0 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive0 x) (.app (.app mo Z) x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep0 lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [Z,x] (.spine_app _ _ _ [Z] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive0,mo,Z,N,lc],by simp [Expr.lbr,mo,Z,lc],.inr rfl⟩)

theorem toMotive0 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo Z) x) (.app motive0 x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive0 lc)
    ⟨by simp [Expr.lbr,mo,Z,lc],by simp [Expr.lbr,motive0,mo,Z,N,lc],.inr rfl⟩)

theorem fromMotive2 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive2 x) (.app (.app mo (.app S nn)) x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep2 lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [.app S nn,x] (.spine_app _ _ _ [.app S nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive2,mo,nn,S,N,lc],by simp [Expr.lbr,mo,nn,S,lc],.inr rfl⟩)

theorem toMotive2 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo (.app S nn)) x) (.app motive2 x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive2 lc)
    ⟨by simp [Expr.lbr,mo,nn,S,lc],by simp [Expr.lbr,motive2,mo,nn,S,N,lc],.inr rfl⟩)

theorem bothBeta : Core.DefEq Γ.1 Γ.2 (.app motive2 yy) (.app motive1 (.app S nn)) true :=
  baseFull (.defeq_red _ _ _ true true true (betaStep2 (x := yy) rfl) (fun _ => toMotive1 (x := .app S nn) rfl)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,motive2,mo,nn,yy,S,N],by simp [Expr.lbr,motive1,mo,yy,nn,S,N],.inr rfl⟩)

theorem zeroConv : Core.DefEq Γ.1 Γ.2 (.app motive0 yy) (.app motive1 Z) true :=
  baseFull (.defeq_red _ _ _ true true true (betaStep0 (x := yy) rfl) (fun _ => toMotive1 (x := Z) rfl)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,motive0,mo,yy,Z,N],by simp [Expr.lbr,motive1,mo,yy,Z,N],.inr rfl⟩)

theorem succConv :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app M2b yy)) (.pi N (.app motive1 (.app S (.bvar 0)))) true :=
  piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl bothBeta

theorem succConv0 :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app (.app mo Z) (.app S (.bvar 0))))
      (.pi N (.app motive0 (.app S (.bvar 0)))) true :=
  piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive0 (x := .app S (.fvar 7 N)) rfl)

theorem checkMotive1 (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive1 mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 7 N) N) rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 yy N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo (.bvar 0)) yy) (T := .sort u) (d := 7) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkMotive0 (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive0 mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 7 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo Z) (.bvar 0)) (T := .sort u) (d := 7) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkMotive2 (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive2 mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have sn := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) nc rfl (by decide) ⟨rfl,rfl⟩
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc sn rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 8 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo (.app S nn)) (.bvar 0)) (T := .sort u) (d := 8) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkBranch0 (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 branch0 (.pi N (.app (.app mo Z) (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h2 h2T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a2 := appCheck (Γ := Γ) (A := N) (B := .app (.app mo Z) (.app S (.bvar 0))) hc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 7 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app h2 (.bvar 0))
    (T := .app (.app mo Z) (.app S (.fvar 7 N))) (d := 7) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,mo,Z,S,N,moTy]) (by decide)

theorem checkBranch2 (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 branch2 (.pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h4 h4T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0)))) hc nc
    rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S nn)) (.app S (.bvar 0))) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 8 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app h4 nn) (.bvar 0))
    (T := .app (.app mo (.app S nn)) (.app S (.fvar 8 N))) (d := 8) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,mo,nn,S,N,moTy]) (by decide)

theorem succConv2 :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0))))
      (.pi N (.app motive2 (.app S (.bvar 0)))) true :=
  piDefEq (d := 8) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive2 (x := .app S (.fvar 8 N)) rfl)

theorem checkZeroInner (slots : NatSlots Γ) (us : UnitSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 zeroInner (.app motive0 yy) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hc casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive0 slots)
    rfl (by decide) ⟨rfl,rfl⟩
  have yc : Core.Check Γ.1 Γ.2 yy N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive0 Z) (.pi (.pi N (.app motive0 (.app S (.bvar 0)))) (.app motive0 (.bvar 2)))) c1 yc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1u := appCheck (Γ := Γ) (A := Un) (B := .app (.app mo Z) Z) h1c (checkUU us) rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive0 Z) (A' := .app (.app mo Z) Z)
    (B := .pi (.pi N (.app motive0 (.app S (.bvar 0)))) (.app motive0 yy)) c2 h1u
    (fun _ => toMotive0 rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive0 (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo Z) (.app S (.bvar 0)))) (B := .app motive0 yy) c3
    (checkBranch0 slots) (fun _ => succConv0) rfl (by decide) ⟨rfl,rfl⟩

theorem checkInner (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 inner (.app motive2 yy) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hc casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive2 slots)
    rfl (by decide) ⟨rfl,rfl⟩
  have yc : Core.Check Γ.1 Γ.2 yy N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive2 Z) (.pi (.pi N (.app motive2 (.app S (.bvar 0)))) (.app motive2 (.bvar 2)))) c1 yc rfl
    (by decide) ⟨rfl,rfl⟩
  have h3c : Core.Check Γ.1 Γ.2 h3 h3T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h3n := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.bvar 0))) Z) h3c nc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive2 Z) (A' := .app (.app mo (.app S nn)) Z)
    (B := .pi (.pi N (.app motive2 (.app S (.bvar 0)))) (.app motive2 yy)) c2 h3n
    (fun _ => toMotive2 rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive2 (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0)))) (B := .app motive2 yy) c3
    (checkBranch2 slots) (fun _ => succConv2) rfl (by decide) ⟨rfl,rfl⟩

theorem checkOuterSucc (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 outerSucc (.pi N (.app M2b yy)) :=
  lamCheck (Γ := Γ) (D := N) (b := cs (.lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))) yy
    (.app h3 (.bvar 0)) (.lam N (.app (.app h4 (.bvar 1)) (.bvar 0)))) (T := .app motive2 yy) (d := 7) (l := L)
    (checkN slots) (checkInner slots hc) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,mo,nn,yy,h3,h4,h3T',h4T',moTy,motive2,S,N,Z,branch2,cs,inner]) (by decide)

theorem matchBody (slots : NatSlots Γ) (us : UnitSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 (cs motive1 xx zeroInner outerSucc) (.app motive1 xx) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hc casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive1 slots)
    rfl (by decide) ⟨rfl,rfl⟩
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive1 Z) (.pi (.pi N (.app motive1 (.app S (.bvar 0)))) (.app motive1 (.bvar 2)))) c1 xc rfl
    (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive1 Z) (A' := .app motive0 yy)
    (B := .pi (.pi N (.app motive1 (.app S (.bvar 0)))) (.app motive1 xx)) c2 (checkZeroInner slots us hc)
    (fun _ => zeroConv) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive1 (.app S (.bvar 0))))
    (A' := .pi N (.app M2b yy)) (B := .app motive1 xx) c3 (checkOuterSucc slots hc)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩


theorem sorts (slots : NatSlots Γ) (us : UnitSlots Γ) :
    Core.Check Γ.1 Γ.2 h1T' (.sort u) ∧ Core.Check Γ.1 Γ.2 h2T' (.sort u) ∧
      Core.Check Γ.1 Γ.2 h3T' (.sort u) ∧ Core.Check Γ.1 Γ.2 h4T' (.sort u) := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have s1 := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f1 rfl (by decide) ⟨rfl,rfl⟩
  have s2 := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f2 rfl (by decide) ⟨rfl,rfl⟩
  have moZ := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩
  have moS := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc s1 rfl (by decide) ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact piCheck (Γ := Γ) (A := Un) (B := .app (.app mo Z) Z) (checkUn us)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moZ (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .app (.app mo Z) (.app S (.bvar 0))) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moZ s1 rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.bvar 0))) Z) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moS (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0))))
      (checkN slots)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.fvar 1 N))) (.app S (.bvar 0))) (checkN slots)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) moS s2 rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl

theorem moSort (slots : NatSlots Γ) : ∃ k, Core.Check Γ.1 Γ.2 moTy (.sort k) :=
  ⟨_,piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl⟩

theorem fromMotiveTop : Core.DefEq Γ.1 Γ.2 (.app motive1 xx) (.app (.app mo xx) yy) true := fromMotive1 rfl

theorem matchChecked (slots : NatSlots Γ) (us : UnitSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    ∃ inferred, Core.Check Γ.1 Γ.2 matchValue inferred ∧ Converts Γ inferred matchType := by
  obtain ⟨k,moS⟩ := moSort slots
  obtain ⟨s1,s2,s3,s4⟩ := sorts slots us
  have top : Core.Check Γ.1 Γ.2 matchValue _ :=
    lamCheck (Γ := Γ) (D := moTy) (b := _) (T := _) (d := 0) (l := _) moS
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN slots)
        (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 2) (l := L) (checkN slots)
          (lamCheck (Γ := Γ) (D := h1T') (b := _) (T := _) (d := 3) (l := u) s1
            (lamCheck (Γ := Γ) (D := h2T') (b := _) (T := _) (d := 4) (l := u) s2
              (lamCheck (Γ := Γ) (D := h3T') (b := _) (T := _) (d := 5) (l := u) s3
                (lamCheck (Γ := Γ) (D := h4T') (b := _) (T := _) (d := 6) (l := u) s4
                  (matchBody slots us hc) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
                (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
              (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
            (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
          (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
        (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide))
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h4,h1T',h2T',h3T',h4T',moTy,motive0,motive1,motive2,nn,M2b,zeroInner,outerSucc,branch0,cs,N,S,Z,Un,UU]) (by decide)
  exact ⟨_,top,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
              (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
                fromMotiveTop)))))))⟩

theorem matchFormed (slots : NatSlots Γ) (us : UnitSlots Γ) : ∃ k, HasSort Γ matchType k := by
  have moS := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  obtain ⟨s1,s2,s3,s4⟩ := sorts slots us
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have yc : Core.Check Γ.1 Γ.2 yy N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc xc rfl (by decide) ⟨rfl,rfl⟩
  have t5 : Core.Check Γ.1 Γ.2 (.app (.app mo xx) yy) (.sort u) :=
    appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 yc rfl (by decide) ⟨rfl,rfl⟩
  have c7 := piCheck (Γ := Γ) (A := h4T') (B := .app (.app mo xx) yy) s4 t5 (by familyImaxFact) rfl
  have c6 := piCheck (Γ := Γ) (A := h3T') (B := .pi h4T' (.app (.app mo xx) yy)) s3 c7 (by familyImaxFact) rfl
  have c5 := piCheck (Γ := Γ) (A := h2T') (B := .pi h3T' (.pi h4T' (.app (.app mo xx) yy))) s2 c6
    (by familyImaxFact) rfl
  have c4 := piCheck (Γ := Γ) (A := h1T') (B := .pi h2T' (.pi h3T' (.pi h4T' (.app (.app mo xx) yy)))) s1 c5
    (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := N)
    (B := .pi h1T' (.pi h2T' (.pi h3T' (.pi h4T' (.app (.app mo xx) (.bvar 4))))))
    (checkN slots) c4 (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N)
    (B := .pi N (.pi h1T' (.pi h2T' (.pi h3T' (.pi h4T' (.app (.app mo (.bvar 5)) (.bvar 4)))))))
    (checkN slots) c3 (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := moTy)
    (B := .pi N (.pi N (.pi h1T (.pi h2T (.pi h3T (.pi h4T (.app (.app (.bvar 6) (.bvar 5)) (.bvar 4))))))))
    moS c2 (by familyImaxFact) rfl,.inl rfl⟩

end VLean.TermAdmission.NatBeqMatch

namespace VLean.TermAdmission.NatBeqMatch
open Core Core.Admission Core.Families
open NatAddWitnessCases (NatSlots casesType)

def matchName : ConLeche.Name := (ConLeche.natName.str "beq").str "match_1"
/-- `Nat.beq.match_1` at index 24, as a transparent definition. -/
def matchPoint : Point := ⟨24,matchName,1,matchType,.definition matchValue⟩

theorem matchClosedType : Closed 1 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 1 matchValue := ⟨rfl,rfl,by decide⟩

theorem matchStep {reserved : Point → Prop} {before : Context} (slots : NatSlots before) (us : UnitSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 24) (authentic : reserved matchPoint) :
    PointStep reserved before matchPoint (publishPoint before matchPoint) := by
  obtain ⟨k,hk⟩ := matchFormed slots us
  obtain ⟨inferred,check,conv⟩ := matchChecked slots us cases
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchUnprotected : matchName ∉ Reserved.protectedNames := by decide

theorem matchStepFor {before : Context} (prior : List Declaration) (slots : NatSlots before) (us : UnitSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 24) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  matchStep slots us cases fresh (fun h => absurd h matchUnprotected)

theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 24 1 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatBeqMatch
