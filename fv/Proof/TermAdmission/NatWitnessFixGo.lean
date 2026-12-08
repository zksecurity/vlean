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
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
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
  appCheck (Γ := G) (A := Tl) (B := N) tf hx lx (by decide) ⟨by simp [Expr.lbr,fl,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,Tl,lx],rfl⟩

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

private theorem lamBind {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

theorem piDefEq2 {A A' S T : Expr} {d : Nat} {mode : Bool} (dom : Core.DefEq G.1 G.2 A A' true)
    (f1 : (Expr.pi A S).fvb ≤ d) (f2 : (Expr.pi A' T).fvb ≤ d) (b1 : S.lbr ≤ 1) (b2 : T.lbr ≤ 1)
    (cl1 : (Expr.pi A S).lbr = 0) (cl2 : (Expr.pi A' T).lbr = 0)
    (body : Core.DefEq G.1 G.2 (plug [.fvar d A] 0 S) (plug [.fvar d A] 0 T) true) :
    Core.DefEq G.1 G.2 (.pi A S) (.pi A' T) mode :=
  baseFull (.defeq_pi _ _ _ _ _ _ d true mode (fun _ => dom) f1 f2
    (plugCorrect [.fvar d A] rfl S 0 b1) (plugCorrect [.fvar d A] rfl T 0 b2) (fun _ => body) ⟨cl1,cl2,Or.inr rfl⟩)

def x7 : Expr := .fvar 7 Tl
def n5 : Expr := .fvar 5 N
def ih6 : Expr := .fvar 6 (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1))))
def h8 : Expr := .fvar 8 (ltApp (.app fl x7) (.app S n5))
def y9 : Expr := .fvar 9 Tl
def hy10 : Expr := .fvar 10 (inv u0 Tl fl y9 x7)

theorem ihSort (s : Slots G) :
    Core.Check G.1 G.2 (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1)))) (.sort (.imax u0 u1)) := by
  have lt := NatDec.typeLt s.basis.order (fApp (fvarT 11) rfl) (fvarN 5) rfl rfl
  have cod := piAt (Γ := G) (d := 12) (A := ltApp (.app fl (.fvar 11 Tl)) n5) (B := .app Ml (.fvar 11 Tl))
    lt (mApp (fvarT 11) rfl) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 11) (A := Tl) tT cod (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem checkS_succ (s : Slots G) : Core.Check G.1 G.2 (.app S n5) N :=
  appCheck (Γ := G) (A := N) (B := N) (checkS s.basis.nat) (fvarN 5) rfl (by decide) ⟨rfl,rfl⟩

theorem succChecked (s : Slots G) :
    Core.Check G.1 G.2 succF
      (.pi N (.pi (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1)))) (.pi Tl
        (.pi (ltApp (.app fl (.bvar 0)) (.app S (.bvar 2))) (.app Ml (.bvar 1)))))) := by
  have invT := NatWitnessFixTypes.invTyped s.basis u0 (tT) (tf) (fvarT 9) (fvarT 7) rfl rfl rfl rfl
  have pr : Core.Check G.1 G.2 (.const 238 [u0]) NatWitnessFixProofs.stepType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.stepProof NatWitnessFixProofs.stepLevels ⟨rfl,rfl⟩)
  have p1 := appCheck (Γ := G) (A := _) (B := _) pr tT rfl (by decide) ⟨by decide,by decide⟩
  have p2 := appCheck (Γ := G) (A := _) (B := _) p1 tf rfl (by decide) ⟨by decide,by decide⟩
  have p3 := appCheck (Γ := G) (A := _) (B := _) p2 (fvarN 5) rfl (by decide) ⟨by decide,by decide⟩
  have p4 := appCheck (Γ := G) (A := _) (B := _) p3 (fvarT 7) rfl (by decide) ⟨by decide,by decide⟩
  have p5 := appCheck (Γ := G) (A := _) (B := _) p4 (baseFull (.check_fvar 8 _ ⟨rfl,rfl⟩)) rfl (by decide)
    ⟨by decide,by decide⟩
  have p6 := appCheck (Γ := G) (A := _) (B := _) p5 (fvarT 9) rfl (by decide) ⟨by decide,by decide⟩
  have p7 := appCheck (Γ := G) (A := _) (B := _) p6 (baseFull (.check_fvar 10 _ ⟨rfl,rfl⟩)) rfl (by decide)
    ⟨by decide,by decide⟩
  have ihC : Core.Check G.1 G.2 ih6 (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1)))) :=
    baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := Tl) (B := .pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1))) ihC
    (fvarT 9) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := ltApp (.app fl y9) n5) (B := .app Ml y9) c1 p7 rfl (by decide)
    ⟨by decide,by decide⟩
  let proof := apps (.const 238 [u0]) [Tl,fl,n5,x7,h8,y9,hy10]
  have l10 := lamBind (G := G) (d := 10) (D := inv u0 Tl fl y9 x7) (e := .app (.app ih6 y9) proof) (T := .app Ml y9)
    invT c2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl
  have l9 := lamBind (G := G) (d := 9) (D := Tl)
    (e := .lam (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app (.app ih6 y9) proof)))
    (T := .pi (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app Ml y9))) tT l10 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl
  have f1 := appCheck (Γ := G) (A := Tl) (B := _) tF (fvarT 7) rfl (by decide) ⟨by decide,by decide⟩
  have f2 := appCheck (Γ := G) (A := _) (B := _) f1 l9 rfl (by decide) ⟨by decide,by decide⟩
  have lt8 := NatDec.typeLt s.basis.order (fApp (fvarT 7) rfl) (checkS_succ s) rfl rfl
  have l8 := lamBind (G := G) (d := 8) (D := ltApp (.app fl x7) (.app S n5))
    (e := .app (.app Fl x7) (.lam Tl (Example.bind 9 0 (.lam (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app (.app ih6 y9) proof))))))
    (T := .app Ml x7) lt8 f2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl
  have l7 := lamBind (G := G) (d := 7) (D := Tl)
    (e := .lam (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app (.app Fl x7) (.lam Tl (Example.bind 9 0
      (.lam (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app (.app ih6 y9) proof))))))))
    (T := .pi (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app Ml x7))) tT l8 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl
  have l6 := lamBind (G := G) (d := 6) (D := .pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1))))
    (e := .lam Tl (Example.bind 7 0 (.lam (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app (.app Fl x7)
      (.lam Tl (Example.bind 9 0 (.lam (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app (.app ih6 y9) proof))))))))))
    (T := .pi Tl (Example.bind 7 0 (.pi (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app Ml x7))))) (ihSort s) l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl
  exact lamBind (G := G) (d := 5) (D := N)
    (e := .lam (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1)))) (Example.bind 6 0 (.lam Tl (Example.bind 7 0
      (.lam (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app (.app Fl x7)
        (.lam Tl (Example.bind 9 0 (.lam (inv u0 Tl fl y9 x7) (Example.bind 10 0 (.app (.app ih6 y9) proof))))))))))))
    (T := .pi (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1))))
      (Example.bind 6 0 (.pi Tl (Example.bind 7 0 (.pi (ltApp (.app fl x7) (.app S n5)) (Example.bind 8 0 (.app Ml x7)))))))
    (checkN s.basis.nat) l6 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,x7,n5,h8,y9,ih6,hy10,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,Expr.lbr,Expr.fvb]) (by decide) rfl

theorem succConv :
    Core.DefEq G.1 G.2
      (.pi N (.pi (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1)))) (.pi Tl
        (.pi (ltApp (.app fl (.bvar 0)) (.app S (.bvar 2))) (.app Ml (.bvar 1))))))
      (.pi N (.pi (.app motF (.bvar 0)) (.app motF (.app S (.bvar 1))))) true := by
  apply piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 6) ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  · exact piOfRed' (e := .app motF n5) (a := Tl) (b := .pi (ltApp (.app fl (.bvar 0)) n5) (.app Ml (.bvar 1)))
      (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)
  · exact piOfRed' (e := .app motF (.app S n5)) (a := Tl)
      (b := .pi (ltApp (.app fl (.bvar 0)) (.app S n5)) (.app Ml (.bvar 1)))
      (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)

theorem bodyChecked (s : Slots G) : Core.Check G.1 G.2 body (.app motF nl) := by
  have c0 : Core.Check G.1 G.2 (.const 3 [.imax u0 u1]) (NaturalLiteral.instRecTypeAt (.imax u0 u1)) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl s.basis.nat.recursor (NaturalLiteral.recLevelsAt _) ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := _) (B := _) c0 (motiveChecked s) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheckC (Γ := G) (A := _) (A' := _) (B := _) c1 (zeroChecked s) (fun _ => zeroConv) rfl
    (by decide) ⟨by decide,by decide⟩
  have c3 := appCheckC (Γ := G) (A := _) (A' := _) (B := _) c2 (succChecked s) (fun _ => succConv) rfl
    (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := N) (B := _) c3 tn rfl (by decide) ⟨by decide,by decide⟩

theorem redToPi {e a b : Expr} {mode : Bool} (r : Core.Red G.1 G.2 e (.pi a b)) (le : e.lbr = 0)
    (lt : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 e (.pi a b) mode :=
  baseFull (.defeq_red _ _ _ true mode false r (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨le,lt,.inr rfl⟩)

theorem workerSort (s : Slots G) :
    Core.Check G.1 G.2 (worker u0 Tl Ml fl) (.sort (.imax u0 (.imax (.imax u0 u1) u1))) := by
  have invT := NatWitnessFixTypes.invTyped s.basis u0 tT tf (fvarT 6) (fvarT 5) rfl rfl rfl rfl
  have c7 := piAt (Γ := G) (d := 7) (A := inv u0 Tl fl (.fvar 6 Tl) (.fvar 5 Tl)) (B := .app Ml (.fvar 6 Tl))
    invT (mApp (fvarT 6) rfl) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have c6 := piAt (Γ := G) (d := 6) (A := Tl) tT c7 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have c5 := piAt (Γ := G) (d := 6) (A := .pi Tl (.pi (inv u0 Tl fl (.bvar 0) (.fvar 5 Tl)) (.app Ml (.bvar 1))))
    (B := .app Ml (.fvar 5 Tl)) c6 (mApp (fvarT 5) rfl) (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (A := Tl) tT c5 (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem measureSort (s : Slots G) : Core.Check G.1 G.2 (measure Tl) (.sort (.max u0 L)) :=
  piAt (Γ := G) (d := 8) tT (checkN s.basis.nat) (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem resultSort : Core.Check G.1 G.2 (result Tl u1) (.sort (.max u0 (.succ u1))) :=
  piAt (Γ := G) (d := 8) tT (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) (by decide) (by decide) rfl rfl

def inferT : Expr :=
  .pi (.sort u0) (Example.bind 0 0 (.pi (result Tl u1) (Example.bind 1 0 (.pi (measure Tl) (Example.bind 2 0
    (.pi (worker u0 Tl Ml fl) (Example.bind 3 0 (.pi N (Example.bind 4 0 (.app motF nl))))))))))

theorem valueChecked (s : Slots G) : Core.Check G.1 G.2 goValue inferT := by
  have m4 := lamBind (G := G) (d := 4) (D := N) (e := body) (T := .app motF nl) (checkN s.basis.nat) (bodyChecked s)
    (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,nl,x7,n5,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,motF,body,Expr.lbr,Expr.fvb]) (by decide) rfl
  have m3 := lamBind (G := G) (d := 3) (D := worker u0 Tl Ml fl) (e := v4) (T := .pi N (Example.bind 4 0 (.app motF nl)))
    (workerSort s) m4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,nl,x7,n5,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,motF,body,Expr.lbr,Expr.fvb]) (by decide) rfl
  have m2 := lamBind (G := G) (d := 2) (D := measure Tl) (e := v3)
    (T := .pi (worker u0 Tl Ml fl) (Example.bind 3 0 (.pi N (Example.bind 4 0 (.app motF nl))))) (measureSort s) m3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,nl,x7,n5,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,motF,body,Expr.lbr,Expr.fvb]) (by decide) rfl
  have m1 := lamBind (G := G) (d := 1) (D := result Tl u1) (e := v2)
    (T := .pi (measure Tl) (Example.bind 2 0 (.pi (worker u0 Tl Ml fl) (Example.bind 3 0 (.pi N (Example.bind 4 0 (.app motF nl)))))))
    resultSort m2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,nl,x7,n5,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,motF,body,Expr.lbr,Expr.fvb]) (by decide) rfl
  exact lamBind (G := G) (d := 0) (D := .sort u0) (e := v1)
    (T := .pi (result Tl u1) (Example.bind 1 0 (.pi (measure Tl) (Example.bind 2 0
      (.pi (worker u0 Tl Ml fl) (Example.bind 3 0 (.pi N (Example.bind 4 0 (.app motF nl)))))))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) m1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Tl,fl,Ml,Fl,nl,x7,n5,ltApp,apps,N,Z,S,NatWitnessFixTypes.measure,NatWitnessFixTypes.order,NatWitnessFixTypes.result,NatWitnessFixTypes.inv,NatWitnessFixTypes.worker,motF,body,Expr.lbr,Expr.fvb]) (by decide) rfl

theorem inferConv : Core.DefEq G.1 G.2 inferT goType false := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact redToPi (e := .app motF nl) (a := Tl) (b := .pi (ltApp (.app fl (.bvar 0)) nl) (.app Ml (.bvar 1)))
    (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)

theorem goFormed (s : Slots G) : ∃ k, HasSort G goType k := by
  have lt := NatDec.typeLt s.basis.order (fApp (fvarT 5) rfl) (fvarN 4) rfl rfl
  have c6 := piAt (Γ := G) (d := 6) (A := ltApp (.app fl (.fvar 5 Tl)) (.fvar 4 N)) (B := .app Ml (.fvar 5 Tl))
    lt (mApp (fvarT 5) rfl) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have c5 := piAt (Γ := G) (d := 5) (A := Tl) tT c6 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have c4 := piAt (Γ := G) (d := 4) (A := N) (checkN s.basis.nat) c5 (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have c3 := piAt (Γ := G) (d := 3) (A := worker u0 Tl Ml fl) (workerSort s) c4 (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  have c2 := piAt (Γ := G) (d := 2) (A := measure Tl) (measureSort s) c3 (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  have c1 := piAt (Γ := G) (d := 1) (A := result Tl u1) resultSort c2 (by familyImaxFact)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort u0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c1 (by familyImaxFact)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

end Typing

theorem goClosedType : Closed 2 goType := ⟨rfl,rfl,by decide⟩
theorem goClosedValue : Closed 2 goValue := ⟨rfl,rfl,by decide⟩

theorem goStep {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 242) (authentic : auth goPoint) :
    PointStep auth G goPoint (publishPoint G goPoint) := by
  obtain ⟨k,hk⟩ := goFormed s
  refine .admit fresh authentic goClosedType k hk ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨goClosedValue,inferT,valueChecked s,.inr inferConv⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 1 => some ConLeche.natZeroName
  | 2 => some ConLeche.natSuccName
  | 3 => some (ConLeche.natName.str "rec")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 156 => some (.str (.str .anonymous "False") "elim")
  | 234 => some (.str .anonymous "InvImage")
  | 236 => some NatWitnessFixProofs.zeroKey
  | 238 => some NatWitnessFixProofs.stepKey
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches hist goPoint = true := by decide

end VLean.TermAdmission.NatWitnessFixGo
