/- `WellFounded.Nat.fix.go` at slot 242: structural recursion on the fuel with `Nat.rec` at motive universe
`imax u v`. The zero minor eliminates the impossible `f x < 0` through the proof at 236 and the successor minor
discharges the recursive premise through the proof at 238. -/
import Proof.TermAdmission.NatWitnessFixProofs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessFixGo
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L S Z)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (NatSlots checkN checkS checkZ fixedConst)
open NatWitnessFixTypes (measure result inv order workerBody worker goTypeAt)
open NatDec (ltApp)
open VLean.TermAdmission.EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero
abbrev u0 : Level := .param 0
abbrev u1 : Level := .param 1

/-! ## The exported record -/

def dumpGoType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.sort (.param 1))) (.pi (.pi (.bvar 1) (.const 0 [])) (.pi (.pi (.bvar 2) (.pi (.pi (.bvar 3) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 4)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.bvar 0)) (.bvar 1)) (.app (.bvar 4) (.bvar 1)))) (.app (.bvar 3) (.bvar 1)))) (.pi (.const 0 []) (.pi (.bvar 4) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 3) (.bvar 0))) (.bvar 1)) (.app (.bvar 5) (.bvar 1)))))))))
def dumpGoValue : Expr := (.lam (.sort (.param 0)) (.lam (.pi (.bvar 0) (.sort (.param 1))) (.lam (.pi (.bvar 1) (.const 0 [])) (.lam (.pi (.bvar 2) (.pi (.pi (.bvar 3) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 4)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.bvar 0)) (.bvar 1)) (.app (.bvar 4) (.bvar 1)))) (.app (.bvar 3) (.bvar 1)))) (.lam (.const 0 []) (.app (.app (.app (.app (.const 3 [.imax (.param 0) (.param 1)]) (.lam (.const 0 []) (.pi (.bvar 5) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 4) (.bvar 0))) (.bvar 1)) (.app (.bvar 6) (.bvar 1)))))) (.lam (.bvar 4) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 3) (.bvar 0))) (.const 1 [])) (.app (.app (.const 156 [.param 1]) (.app (.bvar 5) (.bvar 1))) (.app (.app (.app (.app (.const 236 [.param 0]) (.bvar 6)) (.bvar 4)) (.bvar 1)) (.bvar 0)))))) (.lam (.const 0 []) (.lam (.pi (.bvar 5) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 4) (.bvar 0))) (.bvar 1)) (.app (.bvar 6) (.bvar 1)))) (.lam (.bvar 6) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 5) (.bvar 0))) (.app (.const 2 []) (.bvar 2))) (.app (.app (.bvar 5) (.bvar 1)) (.lam (.bvar 8) (.lam (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 9)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 7)) (.bvar 0)) (.bvar 2)) (.app (.app (.bvar 4) (.bvar 1)) (.app (.app (.app (.app (.app (.app (.app (.const 238 [.param 0]) (.bvar 10)) (.bvar 8)) (.bvar 5)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))))))) (.bvar 0)))))))
def dumpGoProofType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.bvar 1) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 1) (.bvar 0))) (.const 1 [])) (.const 153 [])))))
def dumpFixProofType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.const 0 []) (.pi (.bvar 2) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 2) (.bvar 0))) (.app (.const 2 []) (.bvar 1))) (.pi (.bvar 4) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 5)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 4)) (.bvar 0)) (.bvar 2)) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 5) (.bvar 1))) (.bvar 4)))))))))

def goType : Expr := goTypeAt u0 u1
theorem typeIdentity : goType = dumpGoType := rfl

/-! ## The value, opened over its locals -/

def Tl : Expr := .fvar 0 (.sort u0)
def Ml : Expr := .fvar 1 (result Tl u1)
def fl : Expr := .fvar 2 (measure Tl)
def Fl : Expr := .fvar 3 (worker u0 Tl Ml fl)
def nl : Expr := .fvar 4 N

def motF : Expr :=
  .lam N (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1))))
def zeroF : Expr :=
  .lam Tl (.lam (ltApp (.app fl (.bvar 0)) Z)
    (apps (.const 156 [u1]) [.app Ml (.bvar 1),apps (.const 236 [u0]) [Tl,fl,.bvar 1,.bvar 0]]))
def succF : Expr :=
  .lam N (.lam (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1))))
    (.lam Tl (.lam (ltApp (.app fl (.bvar 0)) (.app S (.bvar 2)))
      (.app (.app Fl (.bvar 1)) (.lam Tl (.lam (inv u0 Tl fl (.bvar 0) (.bvar 2))
        (.app (.app (.bvar 4) (.bvar 1))
          (apps (.const 238 [u0]) [Tl,fl,.bvar 5,.bvar 3,.bvar 2,.bvar 1,.bvar 0]))))))))
def body : Expr := apps (.const 3 [.imax u0 u1]) [motF,zeroF,succF,nl]

def v4 : Expr := .lam N (Example.bind 4 0 body)
def v3 : Expr := .lam (worker u0 Tl Ml fl) (Example.bind 3 0 v4)
def v2 : Expr := .lam (measure Tl) (Example.bind 2 0 v3)
def v1 : Expr := .lam (result Tl u1) (Example.bind 1 0 v2)
def goValue : Expr := .lam (.sort u0) (Example.bind 0 0 v1)
theorem valueIdentity : goValue = dumpGoValue := rfl

def goName : ConLeche.Name := ((((ConLeche.Name.str .anonymous "WellFounded").str "Nat").str "fix").str "go")
def goPoint : Point := ⟨242,goName,2,goType,.definition goValue⟩

/-! ## Typing -/

def feAt : Expr := .pi (.sort u1) (.pi (.const 153 []) (.bvar 1))

structure Slots (G : Context) : Prop where
  basis : NatWitnessFixTypes.Slots G
  falseElim : G.1.constType 156 1 (.pi (.sort (.param 0)) (.pi (.const 153 []) (.bvar 1))) 0
  zeroProof : G.1.constType 236 1 NatWitnessFixProofs.zeroType 0
  stepProof : G.1.constType 238 1 NatWitnessFixProofs.stepType 0

section Typing
variable {G : Context}

theorem tT : Core.Check G.1 G.2 Tl (.sort u0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tM : Core.Check G.1 G.2 Ml (result Tl u1) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tf : Core.Check G.1 G.2 fl (measure Tl) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tF : Core.Check G.1 G.2 Fl (worker u0 Tl Ml fl) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tn : Core.Check G.1 G.2 nl N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem fApp {x : Expr} (hx : Core.Check G.1 G.2 x Tl) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app fl x) N :=
  appCheck (Γ := G) (A := Tl) (B := N) tf hx lx (by decide) ⟨by simp [Expr.lbr,fl,NatWitnessFixTypes.measure,Tl,lx],rfl⟩

theorem mApp {x : Expr} (hx : Core.Check G.1 G.2 x Tl) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app Ml x) (.sort u1) :=
  appCheck (Γ := G) (A := Tl) (B := .sort u1) tM hx lx (by decide) ⟨by simp [Expr.lbr,Ml,result,Tl,lx],rfl⟩

private theorem fvarN (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem fvarT (i : Nat) : Core.Check G.1 G.2 (.fvar i Tl) Tl := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem motiveChecked (s : Slots G) : Core.Check G.1 G.2 motF (.pi N (.sort (.imax u0 u1))) := by
  have lt := NatDec.typeLt s.basis.order (fApp (fvarT 6) rfl) (fvarN 5) rfl rfl
  have cod := piAt (Γ := G) (d := 7) (A := ltApp (.app fl (.fvar 6 Tl)) (.fvar 5 N)) (B := .app Ml (.fvar 6 Tl))
    lt (mApp (fvarT 6) rfl) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have body := piAt (Γ := G) (d := 6) (A := Tl) tT cod (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact lamCheck (Γ := G) (d := 5) (D := N) (b := .pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1))))
    (T := .sort (.imax u0 u1)) (l := L) (checkN s.basis.nat) body (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,Tl,fl,Ml,ltApp,apps]) (by decide)

theorem piOfRed' {e a b : Expr} {mode : Bool} (r : Core.Red G.1 G.2 e (.pi a b)) (le : e.lbr = 0)
    (lt : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 (.pi a b) e mode :=
  baseFull (.defeq_symm _ _ true mode
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨le,lt,.inr rfl⟩))
    ⟨lt,le,.inr rfl⟩)

private theorem feLevels : LInstS (.pi (.sort (.param 0)) (.pi (.const 153 []) (.bvar 1))) [u1] feAt :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
    (.linsts_skip _ _ rfl rfl)

theorem zeroChecked (s : Slots G) :
    Core.Check G.1 G.2 zeroF (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) Z) (.app Ml (.bvar 1)))) := by
  let x5 : Expr := .fvar 5 Tl
  let h6 : Expr := .fvar 6 (ltApp (.app fl x5) Z)
  have fe : Core.Check G.1 G.2 (.const 156 [u1]) feAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.falseElim feLevels ⟨rfl,rfl⟩)
  have e1 := appCheck (Γ := G) (A := .sort u1) (B := .pi (.const 153 []) (.bvar 1)) fe (mApp (fvarT 5) rfl) rfl
    (by decide) ⟨by simp [Expr.lbr,Ml,result,Tl],by simp [Expr.lbr,plug,Ml,result,Tl]⟩
  have pr : Core.Check G.1 G.2 (.const 236 [u0]) NatWitnessFixProofs.zeroType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.zeroProof NatWitnessFixProofs.zeroLevels ⟨rfl,rfl⟩)
  have p1 := appCheck (Γ := G) (A := _) (B := _) pr tT rfl (by decide) ⟨by decide,by decide⟩
  have p2 := appCheck (Γ := G) (A := _) (B := _) p1 tf rfl (by decide) ⟨by decide,by decide⟩
  have p3 := appCheck (Γ := G) (A := _) (B := _) p2 (fvarT 5) rfl (by decide) ⟨by decide,by decide⟩
  have p4 := appCheck (Γ := G) (A := _) (B := _) p3 (baseFull (.check_fvar 6 (ltApp (.app fl x5) Z) ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨by decide,by decide⟩
  have e2 := appCheck (Γ := G) (A := .const 153 []) (B := .app Ml x5) e1 p4 rfl (by decide)
    ⟨by decide,by decide⟩
  have lt := NatDec.typeLt s.basis.order (fApp (fvarT 5) rfl) (checkZ s.basis.nat) rfl rfl
  have l2 := lamCheck (Γ := G) (d := 6) (D := ltApp (.app fl x5) Z)
    (b := apps (.const 156 [u1]) [.app Ml x5,apps (.const 236 [u0]) [Tl,fl,x5,.bvar 0]]) (T := .app Ml x5) (l := .zero)
    lt e2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,x5,ltApp,apps,N,Z]) (by decide)
  exact lamCheck (Γ := G) (d := 5) (D := Tl)
    (b := .lam (ltApp (.app fl (.bvar 0)) Z)
      (apps (.const 156 [u1]) [.app Ml (.bvar 1),apps (.const 236 [u0]) [Tl,fl,.bvar 1,.bvar 0]]))
    (T := .pi (ltApp (.app fl x5) Z) (.app Ml x5)) (l := u0) tT l2 (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,Tl,fl,Ml,x5,ltApp,apps,N,Z]) (by decide)

theorem zeroConv :
    Core.DefEq G.1 G.2 (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) Z) (.app Ml (.bvar 1)))) (.app motF Z) true :=
  piOfRed' (e := .app motF Z) (a := Tl) (b := .pi (ltApp (.app fl (.bvar 0)) Z) (.app Ml (.bvar 1))) (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)

end Typing

end VLean.TermAdmission.NatWitnessFixGo
