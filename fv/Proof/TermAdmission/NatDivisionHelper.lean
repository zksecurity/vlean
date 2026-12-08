/- `Nat.div.go._f` at slot 185: the structural step of the course-of-values recursion. It matches
on the fuel bound, and its successor alternative reads the first field of `Nat.below` at the
predecessor, applied to `y - x` and the exported fuel inequality. -/
import Proof.TermAdmission.NatDivMatch
import Proof.TermAdmission.NatDivisionGo
import Proof.TermAdmission.NatDivisionFuel
import Proof.TermAdmission.WitnessPProd
import Proof.TermAdmission.NatAddWitnessEvidence

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDivHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkS fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open NatDec (ltApp leApp)
open NatDivPoint (positive zeroTerm)
open NatDivFuel (add sub oneTerm)

private abbrev P : Expr := .sort .zero
private def not (p : Expr) : Expr := .app (.const 155 []) p
def bl (t : Expr) : Expr := NatDivGo.below t
def mot : Expr := NatDivGo.motive

/-- The motive of the `Nat.div.go.match_1` application. -/
def matchMotive : Expr := .lam N (.lam (ltApp (.bvar 2) (.bvar 0)) (.pi (bl (.bvar 1)) N))

def update (remainder : Bool) (x : Expr) : Expr :=
  if remainder then x else add x oneTerm

def fallback (remainder : Bool) (x : Expr) : Expr :=
  if remainder then x else zeroTerm

def yesBranch (remainder : Bool) : Expr :=
  .lam (leApp (.bvar 8) (.bvar 4))
    (update remainder (.app (.app (.proj 7 0 (.bvar 1)) (sub (.bvar 5) (.bvar 9)))
      (apps (.const 189 []) [.bvar 5,.bvar 9,.bvar 3,.bvar 8,.bvar 0,.bvar 2])))
def noBranch (remainder : Bool) : Expr :=
  .lam (not (leApp (.bvar 8) (.bvar 4))) (fallback remainder (.bvar 5))

def alt (remainder : Bool) : Expr :=
  .lam N (.lam (ltApp (.bvar 2) (.app S (.bvar 0))) (.lam (bl (.app S (.bvar 1)))
    (apps (.const 166 [L]) [N,leApp (.bvar 8) (.bvar 4),apps (.const 177 []) [.bvar 8,.bvar 4],
      yesBranch remainder,noBranch remainder])))

def helperValueFor (remainder : Bool) : Expr :=
  .lam N (.lam (positive (.bvar 0)) (.lam N (.lam (bl (.bvar 0)) (.lam N (.lam (ltApp (.bvar 0) (.bvar 2))
    (.app (apps (.const 184 [L]) [.bvar 1,matchMotive,.bvar 3,.bvar 0,alt remainder]) (.bvar 2)))))))

def helperName : ConLeche.Name := (ConLeche.natDivName.str "go").str "_f"
def point : Point := ⟨185,helperName,0,NatDivGo.helperType,.definition (helperValueFor false)⟩
def modCore : ConLeche.Name := ConLeche.natName.str "modCore"
def modName : ConLeche.Name := (modCore.str "go").str "_f"
def modPoint : Point := ⟨134,modName,0,NatDivGo.helperType,.definition (helperValueFor true)⟩

structure Slots (G : Context) : Prop where
  fuel : NatDivFuel.Slots G
  below : NatAddGo.BelowFacts G
  recf : NatAddGo.RecFacts G
  pprod : WitnessPProd.Slots G
  matcher : G.1.constType 184 1 NatDivMatch.matchType 0
  fuelLemma : G.1.constType 189 0 NatDivFuel.declType 0
  cond : G.1.constType 166 1 (DiteWitness.diteType 155) 0
  notTy : G.1.constType 155 0 (.pi P P) 0
  succAdd : ∀ i : Nat, Core.DefEq G.1 G.2 (.app S (.fvar i N)) (add (.fvar i N) oneTerm) true

private theorem typeNat (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

local macro "levelsAtOne" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lmax_same _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip)

private abbrev belowType := Expr.pi (.pi N (.sort L)) (.pi N (.sort L))

private theorem belowLevels : LInstS NatAddBelow.declType [L] belowType := by
  unfold NatAddBelow.declType NatAddBelow.motiveTy NatAddBelow.carrier NatAddBelow.resultLevel belowType
  levelsAtOne

theorem typeMot {G : Context} (s : Slots G) : Core.Check G.1 G.2 mot (.pi N (.sort L)) := by
  have ty := NatDec.typeLt s.fuel.order (typeNat G 1) (typeNat G 0) rfl rfl
  have j := piAt (Γ := G) (d := 2) ty (checkN s.fuel.nat) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have k := piAt (Γ := G) (d := 1) (checkN s.fuel.nat) j (.limax_same _) (by decide) (by decide) rfl rfl
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := NatDivGo.result (.bvar 1)) (checkN s.fuel.nat) k
    (by decide) ⟨rfl,rfl⟩ True.intro (by decide)

theorem typeBl {G : Context} (s : Slots G) {k : Expr} (hk : Core.Check G.1 G.2 k N) (cl : k.lbr = 0) :
    Core.Check G.1 G.2 (bl k) (.sort L) := by
  have hc : Core.Check G.1 G.2 (.const 10 [L]) belowType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.below.declared belowLevels ⟨rfl,rfl⟩)
  have h := appCheck (Γ := G) (B := .pi N (.sort L)) hc (typeMot s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := .sort L) h hk cl (by decide)
    ⟨by change max 0 k.lbr = 0; simp [cl],rfl⟩

theorem formed {G : Context} (s : Slots G) : HasSort G NatDivGo.helperType L := by
  have pos := NatDec.typeLt s.fuel.order s.fuel.zero (typeNat G 0) rfl rfl
  have lt5 := NatDec.typeLt s.fuel.order (typeNat G 4) (typeNat G 2) rfl rfl
  have p5 := piAt (Γ := G) (d := 5) lt5 (checkN s.fuel.nat) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have p4 := piAt (Γ := G) (d := 4) (checkN s.fuel.nat) p5 (.limax_same _) (by decide) (by decide) rfl rfl
  have p3 := piAt (Γ := G) (d := 3) (typeBl s (typeNat G 2) rfl) p4 (.limax_same _) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (checkN s.fuel.nat) p3 (.limax_same _) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) pos p2 (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (checkN s.fuel.nat) p1 (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

/-! ## The successor alternative -/

def yv : Expr := .fvar 0 N
def hyv : Expr := .fvar 1 (positive yv)
def xv : Expr := .fvar 2 N
def bv : Expr := .fvar 3 (bl xv)
def zv : Expr := .fvar 4 N
def hv : Expr := .fvar 5 (ltApp zv xv)
def nv : Expr := .fvar 6 N
def hpv : Expr := .fvar 7 (ltApp zv (.app S nv))
def bwv : Expr := .fvar 8 (bl (.app S nv))
def h1v : Expr := .fvar 9 (leApp yv zv)

def lemmaApp (h1 : Expr) : Expr := apps (.const 189 []) [zv,yv,nv,hyv,h1,hpv]
def callApp (h1 : Expr) : Expr := .app (.app (.proj 7 0 bwv) (sub zv yv)) (lemmaApp h1)
def yesBody (remainder : Bool) (h1 : Expr) : Expr := update remainder (callApp h1)
def yesF (remainder : Bool) : Expr := .lam (leApp yv zv) (Example.bind 9 0 (yesBody remainder h1v))
def noF (remainder : Bool) : Expr := .lam (not (leApp yv zv)) (fallback remainder zv)
def diteF (remainder : Bool) : Expr :=
  apps (.const 166 [L]) [N,leApp yv zv,apps (.const 177 []) [yv,zv],yesF remainder,noF remainder]

theorem convLt {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (ltApp zv (.app S nv)) (ltApp zv (add nv oneTerm)) true := by
  have u := s.fuel.order.ltUnfold
  have sh : ∀ xs : List Expr, Core.Shape G.1 (apps (.const 79 [.zero]) xs) := fun xs =>
    .shape_const _ 79 [.zero] xs (IotaWitness.spine 79 [.zero] xs) u.projElim (fun h => (h u.projClass).elim)
      (fun h => by rw [u.projClass] at h; cases h)
  exact baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => s.succAdd 6)
    (sh [N,.const 80 [],zv,.app S nv]) (sh [N,.const 80 [],zv,add nv oneTerm])
    ⟨by decide,by decide,.inr rfl⟩)

theorem typeLemma {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (lemmaApp h1v) (ltApp (sub zv yv) nv) := by
  have c0 : Core.Check G.1 G.2 (.const 189 []) NatDivFuel.declType := fixedConst s.fuelLemma rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := _) (B := _) c0 (typeNat G 4) rfl (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := _) (B := _) a1 (typeNat G 0) rfl (by decide) ⟨by decide,by decide⟩
  have a3 := appCheck (Γ := G) (A := _) (B := _) a2 (typeNat G 6) rfl (by decide) ⟨by decide,by decide⟩
  have a4 := appCheck (Γ := G) (A := _) (B := _) a3 (baseFull (.check_fvar 1 (positive yv) ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨by decide,by decide⟩
  have a5 := appCheck (Γ := G) (A := _) (B := _) a4 (baseFull (.check_fvar 9 (leApp yv zv) ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨by decide,by decide⟩
  exact appCheckC (Γ := G) (A := _) (A' := ltApp zv (.app S nv)) (B := _) a5
    (baseFull (.check_fvar 7 (ltApp zv (.app S nv)) ⟨rfl,rfl⟩)) (fun _ => convLt s) rfl (by decide) ⟨by decide,by decide⟩

theorem typeProj {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (.proj 7 0 bwv) (.app mot nv) :=
  WitnessPProd.firstField s.pprod (baseFull (.check_fvar 8 (bl (.app S nv)) ⟨rfl,rfl⟩))
    (.inr (NatAddGo.belowSuccFvar s.below s.recf L L NatAddWitness.belowLevelOne (p := mot) rfl 6 N))
    (by decide) (by decide) (by decide)

theorem typeCall {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (callApp h1v) N := by
  have sb : Core.Check G.1 G.2 (sub zv yv) N :=
    NatWitnessBinary.checked s.fuel.nat s.fuel.sub (typeNat G 4) (typeNat G 0) rfl rfl
  have c1 := NatDivMatch.appCheckR (Γ := G) (A := N) (A' := N) (B := .pi (ltApp (.bvar 0) nv) N)
    (typeProj s) (Recursive.betaStepRow rfl ⟨by decide,by decide⟩) sb (fun h => (h rfl).elim) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := ltApp (sub zv yv) nv) (B := N) c1 (typeLemma s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem typeYes {G : Context} (s : Slots G) (remainder : Bool) :
    Core.Check G.1 G.2 (yesF remainder) (.pi (leApp yv zv) N) := by
  have sum : Core.Check G.1 G.2 (yesBody remainder h1v) N := by
    cases remainder
    · exact NatWitnessBinary.checked s.fuel.nat s.fuel.add (typeCall s) s.fuel.one (by decide) (by decide)
    · exact typeCall s
  cases remainder <;>
    exact lamCheck (Γ := G) (D := leApp yv zv) (b := Example.bind 9 0 (yesBody _ h1v))
      (T := N) (d := 9) (l := .zero)
      (NatDec.typeLe s.fuel.order.dec.le (typeNat G 0) (typeNat G 4) rfl rfl) (by exact sum)
      (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide)

private def condTypeAt : Expr :=
  .pi (.sort L) (.pi P (.pi (.app (.const 162 []) (.bvar 0))
    (.pi (.pi (.bvar 1) (.bvar 3)) (.pi (.pi (not (.bvar 2)) (.bvar 4)) (.bvar 4)))))

private theorem condLevels : LInstS (DiteWitness.diteType 155) [L] condTypeAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem typeDite {G : Context} (s : Slots G) (remainder : Bool) : Core.Check G.1 G.2 (diteF remainder) N := by
  have le := NatDec.typeLe s.fuel.order.dec.le (typeNat G 0) (typeNat G 4) rfl rfl
  have givenNot := appCheck (Γ := G) (B := P) (fixedConst s.notTy rfl rfl rfl) le (by decide) (by decide)
    ⟨by decide,by decide⟩
  have noTyped : Core.Check G.1 G.2 (noF remainder) (.pi (not (leApp yv zv)) N) := by
    cases remainder
    · exact lamCheck (Γ := G) (d := 9) (D := not (leApp yv zv)) (b := zeroTerm) (l := .zero) givenNot
        s.fuel.zero (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide)
    · exact lamCheck (Γ := G) (d := 9) (D := not (leApp yv zv)) (b := zv) (l := .zero) givenNot
        (typeNat G 4) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by decide)
  have dec₁ := appCheck (Γ := G) (B := .pi N (.app (.const 162 []) (leApp (.bvar 1) (.bvar 0))))
    (fixedConst s.fuel.order.decLe rfl rfl rfl) (typeNat G 0) (by decide) (by decide) ⟨by decide,by decide⟩
  have dec₂ := appCheck (Γ := G) (B := .app (.const 162 []) (leApp yv (.bvar 0))) dec₁ (typeNat G 4)
    (by decide) (by decide) ⟨by decide,by decide⟩
  have call : Core.Check G.1 G.2 (.const 166 [L]) condTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cond condLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := _) (B := _) call (checkN s.fuel.nat) rfl (by decide) ⟨by decide,by decide⟩
  have g := appCheck (Γ := G) (A := _) (B := _) f le (by decide) (by decide) ⟨by decide,by decide⟩
  have h := appCheck (Γ := G) (A := _) (B := _) g dec₂ (by decide) (by decide) ⟨by decide,by decide⟩
  cases remainder
  · have hit := appCheck (Γ := G) (A := _) (B := _) h (typeYes s false) (by decide) (by decide) ⟨by decide,by decide⟩
    exact appCheck (Γ := G) (A := _) (B := N) hit noTyped (by decide) (by decide) ⟨by decide,by decide⟩
  · have hit := appCheck (Γ := G) (A := _) (B := _) h (typeYes s true) (by decide) (by decide) ⟨by decide,by decide⟩
    exact appCheck (Γ := G) (A := _) (B := N) hit noTyped (by decide) (by decide) ⟨by decide,by decide⟩

private theorem lamBind {G : Context} {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

def altE (remainder : Bool) : Expr :=
  .lam N (Example.bind 6 0 (.lam (ltApp zv (.app S nv)) (Example.bind 7 0 (.lam (bl (.app S nv))
    (Example.bind 8 0 (diteF remainder))))))
def altTy : Expr := .pi N (.pi (ltApp zv (.app S (.bvar 0))) (.pi (bl (.app S (.bvar 1))) N))

local macro "typeAltBranch" G:ident s:ident r:term : tactic => `(tactic|
  (
    have sn := appCheck (Γ := $G) (B := N) (checkS ($s).fuel.nat) (typeNat $G 6) rfl (by decide) ⟨rfl,rfl⟩
    have l8 := lamBind (G := $G) (d := 8) (D := bl (.app S nv)) (e := (diteF $r)) (T := N) (typeBl $s sn rfl) (typeDite $s $r)
      (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
    have l7 := lamBind (G := $G) (d := 7) (D := ltApp zv (.app S nv)) (e := .lam (bl (.app S nv)) (Example.bind 8 0 (diteF $r)))
      (T := .pi (bl (.app S nv)) N) (NatDec.typeLt ($s).fuel.order (typeNat $G 4) sn rfl rfl) l8
      (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
    exact lamBind (G := $G) (d := 6) (D := N) (e := .lam (ltApp zv (.app S nv)) (Example.bind 7 0 (.lam (bl (.app S nv)) (Example.bind 8 0 (diteF $r)))))
      (T := .pi (ltApp zv (.app S nv)) (.pi (bl (.app S nv)) N)) (checkN ($s).fuel.nat) l7
      (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl))

theorem typeAlt {G : Context} (s : Slots G) (remainder : Bool) : Core.Check G.1 G.2 (altE remainder) altTy := by
  cases remainder
  · typeAltBranch G s false
  · typeAltBranch G s true

def matchAtL : Expr :=
  .pi N (.pi (.pi N (.pi (ltApp (.bvar 1) (.bvar 0)) (.sort L)))
    (.pi N (.pi (ltApp (.bvar 2) (.bvar 0))
      (.pi (.pi N (.pi (ltApp (.bvar 4) (.app S (.bvar 0))) (.app (.app (.bvar 4) (.app S (.bvar 1))) (.bvar 0))))
        (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1))))))

private theorem matchLevels : LInstS NatDivMatch.matchType [L] matchAtL := by
  unfold NatDivMatch.matchType matchAtL
  levelsAtOne

def mmotF : Expr := .lam N (.lam (ltApp zv (.bvar 0)) (.pi (bl (.bvar 1)) N))

theorem typeMatchMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 mmotF (.pi N (.pi (ltApp zv (.bvar 0)) (.sort L))) := by
  have x6 := typeNat G 6
  have bx := typeBl s x6 rfl
  have body := piAt (Γ := G) (d := 8) bx (checkN s.fuel.nat) (.limax_same _) (by decide) (by decide) rfl rfl
  have inner := lamCheck (Γ := G) (d := 7) (D := ltApp zv (.fvar 6 N)) (b := .pi (bl (.fvar 6 N)) N) (T := .sort L) (l := .zero)
    (NatDec.typeLt s.fuel.order (typeNat G 4) x6 rfl rfl) body (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide)
  exact lamCheck (Γ := G) (d := 6) (D := N) (b := .lam (ltApp zv (.bvar 0)) (.pi (bl (.bvar 1)) N))
    (T := .pi (ltApp zv (.fvar 6 N)) (.sort L)) (l := L) (checkN s.fuel.nat) inner (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide)

theorem piOfRed' {G : Context} {e a b : Expr} (r : Core.Red G.1 G.2 e (.pi a b)) (le : e.lbr = 0)
    (lt : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 (.pi a b) e true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨le,lt,.inr rfl⟩)) ⟨lt,le,.inr rfl⟩)

theorem convAlt {G : Context} :
    Core.DefEq G.1 G.2 altTy
      (.pi N (.pi (ltApp zv (.app S (.bvar 0))) (.app (.app mmotF (.app S (.bvar 1))) (.bvar 0)))) true := by
  apply piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piOfRed' (NatDivMatch.redMot2 rfl rfl) (by decide) (by decide)

def matchCall (remainder : Bool) : Expr := .app (apps (.const 184 [L]) [zv,mmotF,xv,hv,altE remainder]) bv

local macro "typeMatchCallBranch" G:ident s:ident r:term : tactic => `(tactic|
  (
      have c0 : Core.Check ($G).1 ($G).2 (.const 184 [L]) matchAtL :=
        baseFull (.check_const _ _ 0 _ _ _ rfl ($s).matcher matchLevels ⟨rfl,rfl⟩)
      have m1 := appCheck (Γ := $G) (A := _) (B := _) c0 (typeNat $G 4) rfl (by decide) ⟨by decide,by decide⟩
      have m2 := appCheck (Γ := $G) (A := _) (B := _) m1 (typeMatchMotive $s) rfl (by decide) ⟨by decide,by decide⟩
      have m3 := appCheck (Γ := $G) (A := _) (B := _) m2 (typeNat $G 2) rfl (by decide) ⟨by decide,by decide⟩
      have m4 := appCheck (Γ := $G) (A := _) (B := _) m3 (baseFull (.check_fvar 5 (ltApp zv xv) ⟨rfl,rfl⟩)) rfl
        (by decide) ⟨by decide,by decide⟩
      have m5 := appCheckC (Γ := $G) (A := _) (A' := altTy) (B := _) m4 (typeAlt $s $r) (fun _ => convAlt) rfl
        (by decide) ⟨by decide,by decide⟩
      exact NatDivMatch.appCheckR (Γ := $G) (A := bl xv) (A' := bl xv) (B := N) m5
        (NatDivMatch.redMot2 (t := .pi (bl xv) N) rfl rfl) (baseFull (.check_fvar 3 (bl xv) ⟨rfl,rfl⟩))
        (fun h => (h rfl).elim) rfl (by decide) ⟨by decide,by decide⟩))

theorem typeMatchCall {G : Context} (s : Slots G) (remainder : Bool) :
    Core.Check G.1 G.2 (matchCall remainder) N := by
  cases remainder
  · typeMatchCallBranch G s false
  · typeMatchCallBranch G s true

/-! ## The helper -/

def v5 (remainder : Bool) : Expr := .lam (ltApp zv xv) (Example.bind 5 0 (matchCall remainder))
def v4 (remainder : Bool) : Expr := .lam N (Example.bind 4 0 (v5 remainder))
def v3 (remainder : Bool) : Expr := .lam (bl xv) (Example.bind 3 0 (v4 remainder))
def v2 (remainder : Bool) : Expr := .lam N (Example.bind 2 0 (v3 remainder))
def v1 (remainder : Bool) : Expr := .lam (positive yv) (Example.bind 1 0 (v2 remainder))
def v0 (remainder : Bool) : Expr := .lam N (Example.bind 0 0 (v1 remainder))

example (remainder : Bool) : v0 remainder = helperValueFor remainder := by cases remainder <;> rfl

local macro "checkWorkerBranch" G:ident s:ident r:term : tactic => `(tactic|
  (
     have pos := NatDec.typeLt ($s).fuel.order ($s).fuel.zero (typeNat $G 0) rfl rfl
     have lt5 := NatDec.typeLt ($s).fuel.order (typeNat $G 4) (typeNat $G 2) rfl rfl
     have l5 := lamBind (G := $G) (d := 5) (D := ltApp zv xv) (e := (matchCall $r)) (T := N) lt5 (typeMatchCall $s $r) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
     have l4 := lamBind (G := $G) (d := 4) (D := N) (e := (v5 $r)) (T := .pi (ltApp zv xv) N) (checkN ($s).fuel.nat) l5 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
     have l3 := lamBind (G := $G) (d := 3) (D := bl xv) (e := (v4 $r)) (T := .pi N (.pi (ltApp (.bvar 0) xv) N))
       (typeBl $s (typeNat $G 2) rfl) l4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
     have l2 := lamBind (G := $G) (d := 2) (D := N) (e := (v3 $r)) (T := .pi (bl xv) (.pi N (.pi (ltApp (.bvar 0) xv) N)))
       (checkN ($s).fuel.nat) l3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
     have l1 := lamBind (G := $G) (d := 1) (D := positive yv) (e := (v2 $r))
       (T := .pi N (.pi (bl (.bvar 0)) (.pi N (.pi (ltApp (.bvar 0) (.bvar 2)) N)))) pos l2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl
     exact lamBind (G := $G) (d := 0) (D := N) (e := (v1 $r))
       (T := .pi (positive yv) (.pi N (.pi (bl (.bvar 0)) (.pi N (.pi (ltApp (.bvar 0) (.bvar 2)) N))))) (checkN ($s).fuel.nat) l1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,N,S,hyv,xv,bv,zv,hv,nv,hpv,bwv,h1v,yv,bl,mot,ltApp,leApp,NatDivPoint.positive,zeroTerm,apps,NatDivGo.below,NatDivGo.motive,NatDivGo.result,NatWitnessOfNat.numeral]) (by decide) rfl))

theorem checked {G : Context} (s : Slots G) (remainder : Bool) :
    Core.Check G.1 G.2 (helperValueFor remainder) NatDivGo.helperType := by
  cases remainder
  · checkWorkerBranch G s false
  · checkWorkerBranch G s true

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 185) (authentic : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : helperValueFor false = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,NatDivGo.helperType,checked s false,.inl rfl⟩

theorem modStep {G : Context} {auth : Point → Prop} (s : Slots G)
    (fresh : Fresh G 134) (authentic : auth modPoint) : PointStep auth G modPoint (publishPoint G modPoint) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : helperValueFor true = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,NatDivGo.helperType,checked s true,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 2 => some ConLeche.natSuccName
  | 7 => some (.str .anonymous "PProd")
  | 10 => some (ConLeche.natName.str "below")
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 74 => some (.str (.str .anonymous "LE") "le")
  | 75 => some (.str .anonymous "instLENat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 96 => some (.str .anonymous "instAddNat")
  | 100 => some (.str (.str .anonymous "HAdd") "hAdd")
  | 101 => some (.str .anonymous "instHAdd")
  | 106 => some (.str .anonymous "instSubNat")
  | 110 => some (.str (.str .anonymous "HSub") "hSub")
  | 111 => some (.str .anonymous "instHSub")
  | 155 => some (.str .anonymous "Not")
  | 166 => some (.str .anonymous "dite")
  | 177 => some NatDec.decLeName
  | 184 => some NatDivMatch.matchName
  | 189 => some NatDivFuel.key
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

set_option maxRecDepth 100000 in
theorem modAuthenticated : Reserved.pointMatches reference modPoint = true := by decide

end VLean.TermAdmission.NatDivHelper
