/- Nat.ble.match_1: two nested Nat.casesOn with three alternatives. -/
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBleMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS u mTy sBody casesType)
open NatAddWitnessCases.MatchOne (moTy piDefEq appCheckC casesLevels)

variable {Γ : Context}

def h1T : Expr := .pi N (.app (.app (.bvar 3) Z) (.bvar 0))
def h2T : Expr := .pi N (.app (.app (.bvar 4) (.app S (.bvar 0))) Z)
def h3T : Expr := .pi N (.pi N (.app (.app (.bvar 6) (.app S (.bvar 1))) (.app S (.bvar 0))))

/-- `Nat.ble.match_1`'s type. -/
def matchType : Expr :=
  .pi moTy (.pi N (.pi N (.pi h1T (.pi h2T (.pi h3T (.app (.app (.bvar 5) (.bvar 4)) (.bvar 3)))))))

def cs (m x z s : Expr) : Expr := .app (.app (.app (.app (.const 11 [u]) m) x) z) s

/-- `Nat.ble.match_1`'s value: `Nat.casesOn` on the first argument, then on the second. -/
def matchValue : Expr :=
  .lam moTy (.lam N (.lam N (.lam h1T (.lam h2T (.lam h3T
    (cs (.lam N (.app (.app (.bvar 6) (.bvar 0)) (.bvar 4))) (.bvar 4) (.app (.bvar 2) (.bvar 3))
      (.lam N (cs (.lam N (.app (.app (.bvar 7) (.app S (.bvar 1))) (.bvar 0))) (.bvar 4)
        (.app (.bvar 2) (.bvar 0)) (.lam N (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))))))))

def mo : Expr := .fvar 0 moTy
def xx : Expr := .fvar 1 N
def yy : Expr := .fvar 2 N
def h1T' : Expr := .pi N (.app (.app mo Z) (.bvar 0))
def h2T' : Expr := .pi N (.app (.app mo (.app S (.bvar 0))) Z)
def h3T' : Expr := .pi N (.pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0))))
def h1 : Expr := .fvar 3 h1T'
def h2 : Expr := .fvar 4 h2T'
def h3 : Expr := .fvar 5 h3T'
def nn : Expr := .fvar 6 N
def motive1 : Expr := .lam N (.app (.app mo (.bvar 0)) yy)
def motive2 : Expr := .lam N (.app (.app mo (.app S nn)) (.bvar 0))
def branch2 : Expr := .lam N (.app (.app h3 nn) (.bvar 0))
def inner : Expr := cs motive2 yy (.app h2 nn) branch2
def outerSucc : Expr :=
  .lam N (cs (.lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))) yy (.app h2 (.bvar 0))
    (.lam N (.app (.app h3 (.bvar 1)) (.bvar 0))))

theorem betaStep1 {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive1 x) (.app (.app mo x) yy) :=
  Recursive.beta lc (a := N) (b := .app (.app mo (.bvar 0)) yy) (by decide)
    ⟨by simp [Expr.lbr,motive1,mo,yy,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,yy,lc]⟩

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

theorem fromMotive2 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive2 x) (.app (.app mo (.app S nn)) x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep2 lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [.app S nn,x] (.spine_app _ _ _ [.app S nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive2,mo,nn,S,N,lc],by simp [Expr.lbr,mo,nn,S,lc],.inr rfl⟩)

theorem toMotive2 {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo (.app S nn)) x) (.app motive2 x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive2 lc)
    ⟨by simp [Expr.lbr,mo,nn,S,lc],by simp [Expr.lbr,motive2,mo,nn,S,N,lc],.inr rfl⟩)

def M2b : Expr := .lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))

theorem bothBeta : Core.DefEq Γ.1 Γ.2 (.app motive2 yy) (.app motive1 (.app S nn)) true :=
  baseFull (.defeq_red _ _ _ true true true (betaStep2 (x := yy) rfl) (fun _ => toMotive1 (x := .app S nn) rfl)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,motive2,mo,nn,yy,S,N],by simp [Expr.lbr,motive1,mo,yy,nn,S,N],.inr rfl⟩)

theorem succConv :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app M2b yy)) (.pi N (.app motive1 (.app S (.bvar 0)))) true :=
  piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl bothBeta

theorem checkMotive1 (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive1 mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 6 N) N) rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 yy N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo (.bvar 0)) yy) (T := .sort u) (d := 6) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkMotive2 (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive2 mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have sn := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) nc rfl (by decide) ⟨rfl,rfl⟩
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc sn rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 7 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo (.app S nn)) (.bvar 0)) (T := .sort u) (d := 7) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkBranch2 (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 branch2 (.pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h3 h3T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0)))) hc nc
    rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S nn)) (.app S (.bvar 0))) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 7 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app h3 nn) (.bvar 0))
    (T := .app (.app mo (.app S nn)) (.app S (.fvar 7 N))) (d := 7) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,mo,nn,S,N,moTy]) (by decide)

theorem succConv2 :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0))))
      (.pi N (.app motive2 (.app S (.bvar 0)))) true :=
  piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive2 (x := .app S (.fvar 7 N)) rfl)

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
  have h2c : Core.Check Γ.1 Γ.2 h2 h2T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h2n := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.bvar 0))) Z) h2c nc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive2 Z) (A' := .app (.app mo (.app S nn)) Z)
    (B := .pi (.pi N (.app motive2 (.app S (.bvar 0)))) (.app motive2 yy)) c2 h2n
    (fun _ => toMotive2 rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive2 (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo (.app S nn)) (.app S (.bvar 0)))) (B := .app motive2 yy) c3
    (checkBranch2 slots) (fun _ => succConv2) rfl (by decide) ⟨rfl,rfl⟩

theorem checkOuterSucc (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 outerSucc (.pi N (.app M2b yy)) :=
  lamCheck (Γ := Γ) (D := N) (b := cs (.lam N (.app (.app mo (.app S (.bvar 1))) (.bvar 0))) yy
    (.app h2 (.bvar 0)) (.lam N (.app (.app h3 (.bvar 1)) (.bvar 0)))) (T := .app motive2 yy) (d := 6) (l := L)
    (checkN slots) (checkInner slots hc) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,mo,nn,yy,h2,h3,h2T',h3T',moTy,motive2,S,N,Z]) (by decide)

theorem matchBody (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 (cs motive1 xx (.app h1 yy) outerSucc) (.app motive1 xx) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hc casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive1 slots)
    rfl (by decide) ⟨rfl,rfl⟩
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive1 Z) (.pi (.pi N (.app motive1 (.app S (.bvar 0)))) (.app motive1 (.bvar 2)))) c1 xc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have yc : Core.Check Γ.1 Γ.2 yy N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1y := appCheck (Γ := Γ) (A := N) (B := .app (.app mo Z) (.bvar 0)) h1c yc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive1 Z) (A' := .app (.app mo Z) yy)
    (B := .pi (.pi N (.app motive1 (.app S (.bvar 0)))) (.app motive1 xx)) c2 h1y
    (fun _ => toMotive1 rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive1 (.app S (.bvar 0))))
    (A' := .pi N (.app M2b yy)) (B := .app motive1 xx) c3 (checkOuterSucc slots hc)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩

theorem moSort (slots : NatSlots Γ) : ∃ k, Core.Check Γ.1 Γ.2 moTy (.sort k) :=
  ⟨_,piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl⟩

theorem sorts (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 h1T' (.sort u) ∧ Core.Check Γ.1 Γ.2 h2T' (.sort u) ∧
      Core.Check Γ.1 Γ.2 h3T' (.sort u) := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have s1 := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f1 rfl (by decide) ⟨rfl,rfl⟩
  have s2 := appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f2 rfl (by decide) ⟨rfl,rfl⟩
  have moZ := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩
  have moS := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc s1 rfl (by decide) ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_⟩
  · exact piCheck (Γ := Γ) (A := N) (B := .app (.app mo Z) (.bvar 0)) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moZ f1 rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.bvar 0))) Z) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moS (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.app S (.bvar 1))) (.app S (.bvar 0))))
      (checkN slots)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.app S (.fvar 1 N))) (.app S (.bvar 0))) (checkN slots)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) moS s2 rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl

theorem fromMotiveTop : Core.DefEq Γ.1 Γ.2 (.app motive1 xx) (.app (.app mo xx) yy) true := fromMotive1 rfl

theorem matchChecked (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    ∃ inferred, Core.Check Γ.1 Γ.2 matchValue inferred ∧ Converts Γ inferred matchType := by
  obtain ⟨k,moS⟩ := moSort slots
  obtain ⟨s1,s2,s3⟩ := sorts slots
  have top : Core.Check Γ.1 Γ.2 matchValue _ :=
    lamCheck (Γ := Γ) (D := moTy) (b := _) (T := _) (d := 0) (l := _) moS
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN slots)
        (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 2) (l := L) (checkN slots)
          (lamCheck (Γ := Γ) (D := h1T') (b := _) (T := _) (d := 3) (l := u) s1
            (lamCheck (Γ := Γ) (D := h2T') (b := _) (T := _) (d := 4) (l := u) s2
              (lamCheck (Γ := Γ) (D := h3T') (b := _) (T := _) (d := 5) (l := u) s3
                (matchBody slots hc) (by decide) ⟨rfl,rfl⟩
                (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide))
              (by decide) ⟨rfl,rfl⟩
              (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide))
            (by decide) ⟨rfl,rfl⟩
            (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,xx,yy,h1,h2,h3,h1T',h2T',h3T',moTy,motive1,motive2,nn,M2b,outerSucc,cs,N,S,Z]) (by decide)
  exact ⟨_,top,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
              fromMotiveTop))))))⟩

theorem matchFormed (slots : NatSlots Γ) : ∃ k, HasSort Γ matchType k := by
  have moS := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  obtain ⟨s1,s2,s3⟩ := sorts slots
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have yc : Core.Check Γ.1 Γ.2 yy N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc xc rfl (by decide) ⟨rfl,rfl⟩
  have t5 : Core.Check Γ.1 Γ.2 (.app (.app mo xx) yy) (.sort u) :=
    appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 yc rfl (by decide) ⟨rfl,rfl⟩
  have c6 := piCheck (Γ := Γ) (A := h3T') (B := .app (.app mo xx) yy) s3 t5 (by familyImaxFact) rfl
  have c5 := piCheck (Γ := Γ) (A := h2T') (B := .pi h3T' (.app (.app mo xx) yy)) s2 c6 (by familyImaxFact) rfl
  have c4 := piCheck (Γ := Γ) (A := h1T') (B := .pi h2T' (.pi h3T' (.app (.app mo xx) yy))) s1 c5
    (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := N) (B := .pi h1T' (.pi h2T' (.pi h3T' (.app (.app mo xx) (.bvar 3)))))
    (checkN slots) c4 (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N)
    (B := .pi N (.pi h1T' (.pi h2T' (.pi h3T' (.app (.app mo (.bvar 4)) (.bvar 3)))))) (checkN slots) c3
    (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := moTy)
    (B := .pi N (.pi N (.pi h1T (.pi h2T (.pi h3T (.app (.app (.bvar 5) (.bvar 4)) (.bvar 3)))))))
    moS c2 (by familyImaxFact) rfl,.inl rfl⟩

end VLean.TermAdmission.NatBleMatch

namespace VLean.TermAdmission.NatBleMatch
open Core Core.Admission Core.Families
open NatAddWitnessCases (NatSlots casesType)

def matchName : ConLeche.Name := (ConLeche.natName.str "ble").str "match_1"
/-- `Nat.ble.match_1` at index 19, as a transparent definition. -/
def matchPoint : Point := ⟨19,matchName,1,matchType,.definition matchValue⟩

theorem matchClosedType : Closed 1 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 1 matchValue := ⟨rfl,rfl,by decide⟩

theorem matchStep {reserved : Point → Prop} {before : Context} (slots : NatSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 19) (authentic : reserved matchPoint) :
    PointStep reserved before matchPoint (publishPoint before matchPoint) := by
  obtain ⟨k,hk⟩ := matchFormed slots
  obtain ⟨inferred,check,conv⟩ := matchChecked slots cases
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchUnprotected : matchName ∉ Reserved.protectedNames := by decide

theorem matchStepFor {before : Context} (prior : List Declaration) (slots : NatSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 19) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  matchStep slots cases fresh (fun h => absurd h matchUnprotected)

theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 19 1 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatBleMatch
