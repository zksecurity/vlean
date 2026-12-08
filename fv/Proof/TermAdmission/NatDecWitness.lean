/- The Nat decision procedures at slots 176 to 180: `Nat.decLe._proof_1` (theorem, 176) with its
witness axiom (180), `Nat.decLe` (177), `Nat.decLt` (178) and `Nat.ctorIdx` (179). Every step is
generic over the Nat, order, Decidable and Nat.ble slots it reads. -/
import Proof.TermAdmission.DiteWitness
import Proof.TermAdmission.NatWitnessLE
import Proof.TermAdmission.NatWitnessLT
import Proof.TermAdmission.NatPredWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDec
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS casesType mTy sBody)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatLeFamily (constAt fvarChecked sortChecked)
open NatAddWitness.PProdBlock (piAt)

variable {G : Context}

/-! ## `Nat.ctorIdx` at slot 179 -/

/-- What `Nat.ctorIdx` reads from the history. -/
structure CtorSlots (G : Context) : Prop where
  nat : NatSlots G
  cases : G.1.constType 11 1 casesType 0
  natAddr : G.1.natAddress 0 = true
  zeroAddr : G.1.natCtorAddress 1 = some false
  succAddr : G.1.natCtorAddress 2 = some true

theorem CtorSlots.support (s : CtorSlots G) : Core.NatSlots G.1 :=
  ⟨⟨1,0,_,s.zeroAddr,s.nat.zero⟩,⟨2,0,_,s.succAddr,s.nat.succ⟩⟩

def constMotive : Expr := .lam N N
def ctorIdxType : Expr := .pi N N
def ctorIdxValue : Expr :=
  .lam N (.app (.app (.app (.app (.const 11 [L]) constMotive) (.bvar 0)) (.natLit 0)) (.lam N (.natLit 1)))
def ctorIdxName : ConLeche.Name := ConLeche.natName.str "ctorIdx"
def ctorIdxPoint : Point := ⟨179,ctorIdxName,0,ctorIdxType,.definition ctorIdxValue⟩

private def casesAtL : Expr :=
  .pi (.pi N (.sort L)) (.pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2)))))

local macro "decLevels" : tactic => `(tactic|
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

private theorem casesLevelsL : LInstS casesType [L] casesAtL := by
  unfold casesType casesAtL mTy sBody NatAddWitnessCases.u
  decLevels

private theorem betaFrom {k : Expr} (cl : k.lbr = 0) : Core.DefEq G.1 G.2 (.app constMotive k) N true := by
  have step : Core.Red G.1 G.2 (.app constMotive k) N :=
    Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := N) cl (by decide)
      ⟨by simp [Expr.lbr,constMotive,N,cl],rfl⟩
  exact baseFull (.defeq_red _ _ _ true true true step
    (fun _ => baseFull (.defeq_const 0 [] [] true true (fun _ => rfl) .lvleqa_nil ⟨rfl,rfl,.inr rfl⟩))
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,constMotive,N,cl],rfl,.inr rfl⟩)

private theorem betaTo {k : Expr} (cl : k.lbr = 0) : Core.DefEq G.1 G.2 N (.app constMotive k) true :=
  baseFull (.defeq_symm _ _ true true (betaFrom cl) ⟨rfl,by simp [Expr.lbr,constMotive,N,cl],.inr rfl⟩)

private theorem checkConstMotive (s : CtorSlots G) : Core.Check G.1 G.2 constMotive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := N) (T := .sort L) (checkN s.nat) (checkN s.nat)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private theorem formedIdx (s : CtorSlots G) : HasSort G ctorIdxType L :=
  ⟨_,piCheck (Γ := G) (B := N) (checkN s.nat) (checkN s.nat) (.limax_same _) rfl,.inl rfl⟩

private theorem checkedIdx (s : CtorSlots G) :
    Core.Check G.1 G.2 ctorIdxValue (.pi N (.app constMotive (.bvar 0))) := by
  let x0 := Expr.fvar 0 N
  have hc : Core.Check G.1 G.2 (.const 11 [L]) casesAtL :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevelsL ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .pi N (.sort L))
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) hc (checkConstMotive s) rfl
    (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := G) (A := N)
    (B := .pi (.app constMotive Z) (.pi (.pi N (.app constMotive (.app S (.bvar 0)))) (.app constMotive (.bvar 2)))) c1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 x0 N) rfl (by decide) ⟨rfl,rfl⟩
  have lit0 : Core.Check G.1 G.2 (.natLit 0) N :=
    baseFull (.check_nat _ 0 0 _ (by unfold natBounded; decide) s.natAddr s.nat.former s.support ⟨rfl,rfl⟩)
  have lit1 : Core.Check G.1 G.2 (.natLit 1) N :=
    baseFull (.check_nat _ 0 0 _ (by unfold natBounded; decide) s.natAddr s.nat.former s.support ⟨rfl,rfl⟩)
  have c3 := appCheckC (Γ := G) (A := .app constMotive Z) (A' := N)
    (B := .pi (.pi N (.app constMotive (.app S (.bvar 0)))) (.app constMotive x0)) c2 lit0
    (fun _ => betaTo rfl) rfl (by decide) ⟨rfl,rfl⟩
  have lamOne : Core.Check G.1 G.2 (.lam N (.natLit 1)) (.pi N N) := by
    open EqualityElimination in
    exact lamCheck (Γ := G) (D := N) (b := .natLit 1) (T := N) (d := 1) (l := L) (checkN s.nat) lit1
      (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have c4 := appCheckC (Γ := G) (A := .pi N (.app constMotive (.app S (.bvar 0)))) (A' := .pi N N)
    (B := .app constMotive x0) c3 lamOne
    (fun _ => piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (betaTo (k := .app S (.fvar 1 N)) rfl)) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (D := N) (b := .app (.app (.app (.app (.const 11 [L]) constMotive) (.bvar 0)) (.natLit 0))
    (.lam N (.natLit 1))) (T := .app constMotive x0) (d := 0) (l := L) (checkN s.nat) c4 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,constMotive,N,x0]) (by decide)

private theorem convIdx : Converts G (.pi N (.app constMotive (.bvar 0))) ctorIdxType :=
  .inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (betaFrom (k := .fvar 0 N) rfl))

theorem ctorIdxStep {auth : Point → Prop} (s : CtorSlots G) (fresh : Fresh G 179) (matched : auth ctorIdxPoint) :
    PointStep auth G ctorIdxPoint (publishPoint G ctorIdxPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formedIdx s) ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedIdx s,convIdx⟩


/-! ## `Nat.decLe._proof_1` at slot 176 and its witness axiom at 180 -/

private def Pr : Expr := .sort .zero
private def Bl : Expr := .const 15 []
private def Refl (b p : Expr) : Expr := .app (.app (.const 159 []) b) p
private def leApp (x y : Expr) : Expr := apps (.const 74 [.zero]) [N,.const 75 [],x,y]
private def bleApp (bl : Nat) (x y : Expr) : Expr := apps (.const bl []) [x,y]

/-- `∀ n m, Bool.Reflects (Nat.ble n m) (n ≤ m)`. -/
def thmType (bl : Nat) : Expr :=
  .pi N (.pi N (Refl (bleApp bl (.bvar 1) (.bvar 0)) (leApp (.bvar 1) (.bvar 0))))

def thmName : ConLeche.Name := (ConLeche.natName.str "decLe").str "_proof_1"
def witnessName : ConLeche.Name := thmName.str "witness"
def witnessPoint (bl : Nat) : Point := ⟨180,witnessName,0,thmType bl,.axiomDecl⟩
def thmPoint (bl : Nat) : Point := ⟨176,thmName,0,thmType bl,.theoremDecl (.const 180 [])⟩

/-- What `Nat.decLe` and its proof read from the history. -/
structure LeSlots (bl : Nat) (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  bool : G.1.constType 15 0 (.sort (.succ .zero)) 0
  refl : G.1.constType 159 0 (.pi Bl (.pi Pr Pr)) 0
  ble : G.1.constType bl 0 (.pi N (.pi N Bl)) 0
  leFormer : G.1.constType 74 1 NatWitnessLE.projType 0
  leInst : G.1.constType 75 0 NatWitnessLE.instType 0

private def projAtZero : Expr :=
  .pi (.sort L) (.pi (.app (.const 71 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) Pr)))

private theorem projLevels : LInstS NatWitnessLE.projType [.zero] projAtZero := by
  unfold NatWitnessLE.projType projAtZero Pr
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

variable {bl : Nat}

private theorem typeN (s : LeSlots bl G) : Core.Check G.1 G.2 N (.sort L) := constAt s.nat rfl rfl rfl

private theorem typeLe (s : LeSlots bl G) {x y : Expr} (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y N)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (leApp x y) Pr := by
  have hc : Core.Check G.1 G.2 (.const 74 [.zero]) projAtZero :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.leFormer projLevels ⟨rfl,rfl⟩)
  have h1 := appCheck (Γ := G) (A := .sort L)
    (B := .pi (.app (.const 71 [.zero]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) Pr))) hc (typeN s) rfl
    (by decide) ⟨rfl,rfl⟩
  have h2 := appCheck (Γ := G) (A := .app (.const 71 [.zero]) N) (B := .pi N (.pi N Pr)) h1
    (constAt s.leInst rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩
  have h3 := appCheck (Γ := G) (A := N) (B := .pi N Pr) h2 cx lx (by decide) ⟨by simp [Expr.lbr,lx,Core.Families.Example.Natural.N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := Pr) h3 cy ly (by decide) ⟨by simp [Expr.lbr,lx,ly,Core.Families.Example.Natural.N],rfl⟩

private theorem typeBle (s : LeSlots bl G) {x y : Expr} (cx : Core.Check G.1 G.2 x N) (cy : Core.Check G.1 G.2 y N)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (bleApp bl x y) Bl := by
  have h1 := appCheck (Γ := G) (A := N) (B := .pi N Bl) (constAt s.ble rfl rfl rfl) cx lx (by decide)
    ⟨by simp [Expr.lbr,lx,Core.Families.Example.Natural.N],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := Bl) h1 cy ly (by decide) ⟨by simp [Expr.lbr,lx,ly,Core.Families.Example.Natural.N],rfl⟩

private theorem typeRefl (s : LeSlots bl G) {b p : Expr} (cb : Core.Check G.1 G.2 b Bl) (cp : Core.Check G.1 G.2 p Pr)
    (lb : b.lbr = 0) (lp : p.lbr = 0) : Core.Check G.1 G.2 (Refl b p) Pr := by
  have h1 := appCheck (Γ := G) (A := Bl) (B := .pi Pr Pr) (constAt s.refl rfl rfl rfl) cb lb (by decide)
    ⟨by simp [Expr.lbr,lb],rfl⟩
  exact appCheck (Γ := G) (A := Pr) (B := Pr) h1 cp lp (by decide) ⟨by simp [Expr.lbr,lb,lp],rfl⟩

private theorem formedThm (s : LeSlots bl G) : HasSort G (thmType bl) .zero := by
  have c0 : Core.Check G.1 G.2 (Expr.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 : Core.Check G.1 G.2 (Expr.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := typeRefl s (typeBle s c0 c1 rfl rfl) (typeLe s c0 c1 rfl rfl) (by simp [bleApp,apps,Expr.lbr,Core.Families.Example.Natural.N])
    (by simp [leApp,apps,Expr.lbr,Core.Families.Example.Natural.N])
  have i1 := piAt (Γ := G) (d := 1) (A := N)
    (B := Refl (bleApp bl (.fvar 0 N) (.fvar 1 N)) (leApp (.fvar 0 N) (.fvar 1 N))) (typeN s) body
    (.limax_zero_r _) (by simp [Expr.fvb,Example.bind,Refl,bleApp,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Refl,bleApp,leApp,apps,N])
    (by simp [Example.plug,Example.bind,Refl,bleApp,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Refl,bleApp,leApp,apps,N])
  exact ⟨_,piAt (Γ := G) (d := 0) (A := N) (typeN s) i1 (.limax_zero_r _)
    (by simp [Expr.fvb,Example.bind,Refl,bleApp,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Refl,bleApp,leApp,apps,N])
    (by simp [Example.plug,Example.bind,Refl,bleApp,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Refl,bleApp,leApp,apps,N]),.inl rfl⟩


private theorem closedThm : Closed 0 (thmType bl) := ⟨rfl,rfl,by simp [thmType,Refl,bleApp,leApp,apps,exprLpb,lpb,Core.Families.Example.Natural.N]⟩

/-- The witness axiom at slot 180 carries the exact type of `Nat.decLe._proof_1`. -/
theorem witnessStep {auth : Point → Prop} (s : LeSlots bl G) (fresh : Fresh G 180) (matched : auth (witnessPoint bl)) :
    PointStep auth G (witnessPoint bl) (publishPoint G (witnessPoint bl)) :=
  .admit fresh matched closedThm .zero (formedThm s) (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- `Nat.decLe._proof_1` at slot 176, with the witness axiom as its body. -/
theorem thmStep {auth : Point → Prop} (s : LeSlots bl G) (witness : G.1.constType 180 0 (thmType bl) 0)
    (fresh : Fresh G 176) (matched : auth (thmPoint bl)) :
    PointStep auth G (thmPoint bl) (publishPoint G (thmPoint bl)) := by
  refine .admit fresh matched closedThm .zero (formedThm s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  refine ⟨⟨rfl,rfl,by simp [exprLpb]⟩,thmType bl,?_,.inl rfl⟩
  exact constAt witness rfl (by simp [thmType,Refl,bleApp,leApp,apps,exprLpb,lpb,Core.Families.Example.Natural.N]) rfl


/-! ## `Nat.decLe` at slot 177 -/

private def Dec : Expr := .const 162 []
private def Intro : Expr := .const 163 []

/-- What `Nat.decLe` reads besides the order slots. -/
structure DecSlots (bl : Nat) (G : Context) : Prop where
  le : LeSlots bl G
  decF : G.1.constType 162 0 DecidableClass.formerType 0
  decC : G.1.constType 163 0 DecidableClass.ctorType 0
  proof : G.1.constType 176 0 (thmType bl) 0

def decLeType : Expr := .pi N (.pi N (.app Dec (leApp (.bvar 1) (.bvar 0))))
def decLeValue (bl : Nat) : Expr :=
  .lam N (.lam N (apps Intro [leApp (.bvar 1) (.bvar 0),bleApp bl (.bvar 1) (.bvar 0),
    apps (.const 176 []) [.bvar 1,.bvar 0]]))
def decLeName : ConLeche.Name := ConLeche.natName.str "decLe"
def decLePoint (bl : Nat) : Point := ⟨177,decLeName,0,decLeType,.definition (decLeValue bl)⟩

private theorem typeDec (s : DecSlots bl G) {p : Expr} (cp : Core.Check G.1 G.2 p Pr) (lp : p.lbr = 0) :
    Core.Check G.1 G.2 (.app Dec p) (.sort (.succ .zero)) :=
  appCheck (Γ := G) (A := Pr) (B := .sort (.succ .zero)) (constAt s.decF rfl rfl rfl) cp lp (by decide) ⟨by simp [Expr.lbr,Dec,lp],rfl⟩

private theorem formedDecLe (s : DecSlots bl G) : HasSort G decLeType L := by
  have c0 : Core.Check G.1 G.2 (Expr.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 : Core.Check G.1 G.2 (Expr.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := typeDec s (typeLe s.le c0 c1 rfl rfl) (by simp [leApp,apps,Expr.lbr,Core.Families.Example.Natural.N])
  have i1 := piAt (Γ := G) (d := 1) (A := N) (B := .app Dec (leApp (.fvar 0 N) (.fvar 1 N))) (typeN s.le) body
    (.limax_same _) (by simp [Expr.fvb,Example.bind,Dec,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Dec,leApp,apps,N])
    (by simp [Example.plug,Example.bind,Dec,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Dec,leApp,apps,N])
  exact ⟨_,piAt (Γ := G) (d := 0) (A := N) (typeN s.le) i1 (.limax_same _)
    (by simp [Expr.fvb,Example.bind,Dec,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Dec,leApp,apps,N])
    (by simp [Example.plug,Example.bind,Dec,leApp,apps,N]) (by simp [Expr.lbr,Example.bind,Dec,leApp,apps,N]),.inl rfl⟩


private theorem checkedDecLe (s : DecSlots bl G) : Core.Check G.1 G.2 (decLeValue bl) decLeType := by
  let x0 := Expr.fvar 0 N
  let y1 := Expr.fvar 1 N
  have c0 : Core.Check G.1 G.2 x0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 : Core.Check G.1 G.2 y1 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have lp : (leApp x0 y1).lbr = 0 := by simp [leApp,apps,Expr.lbr,x0,y1,Core.Families.Example.Natural.N]
  have lb : (bleApp bl x0 y1).lbr = 0 := by simp [bleApp,apps,Expr.lbr,x0,y1,Core.Families.Example.Natural.N]
  have i0 : Core.Check G.1 G.2 Intro DecidableClass.ctorType := constAt s.decC rfl rfl rfl
  have i1 := appCheck (Γ := G) (A := Pr) (B := .pi Bl (.pi (Refl (.bvar 0) (.bvar 1)) (.app Dec (.bvar 2)))) i0
    (typeLe s.le c0 c1 rfl rfl) lp (by decide) ⟨by simp [Expr.lbr,lp,Intro],rfl⟩
  have i2 := appCheck (Γ := G) (A := Bl) (B := .pi (Refl (.bvar 0) (leApp x0 y1)) (.app Dec (leApp x0 y1))) i1
    (typeBle s.le c0 c1 rfl rfl) lb (by simp [Expr.lbr,Refl,Dec,leApp,apps,x0,y1,Core.Families.Example.Natural.N])
    ⟨by simp [Expr.lbr,lp,lb,Intro],rfl⟩
  have pr : Core.Check G.1 G.2 (apps (.const 176 []) [x0,y1]) (Refl (bleApp bl x0 y1) (leApp x0 y1)) := by
    have p1 := appCheck (Γ := G) (A := N) (B := .pi N (Refl (bleApp bl (.bvar 1) (.bvar 0)) (leApp (.bvar 1) (.bvar 0))))
      (constAt s.proof rfl (by simp [thmType,Refl,bleApp,leApp,apps,exprLpb,lpb,Core.Families.Example.Natural.N]) rfl) c0 rfl
      (by simp [Expr.lbr,Refl,bleApp,leApp,apps,Core.Families.Example.Natural.N]) ⟨by simp [Expr.lbr,x0],rfl⟩
    exact appCheck (Γ := G) (A := N) (B := Refl (bleApp bl x0 (.bvar 0)) (leApp x0 (.bvar 0))) p1 c1 rfl
      (by simp [Expr.lbr,Refl,bleApp,leApp,apps,x0,Core.Families.Example.Natural.N]) ⟨by simp [Expr.lbr,x0,y1],rfl⟩
  have i3 := appCheck (Γ := G) (A := Refl (bleApp bl x0 y1) (leApp x0 y1)) (B := .app Dec (leApp x0 y1)) i2 pr
    (by simp [Expr.lbr,Refl,bleApp,leApp,apps,x0,y1,Core.Families.Example.Natural.N])
    (by simp [Expr.lbr,Dec,leApp,apps,x0,y1,Core.Families.Example.Natural.N])
    ⟨by simp [Expr.lbr,Refl,bleApp,leApp,apps,x0,y1,Dec,Intro,Core.Families.Example.Natural.N],rfl⟩
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := N) (b := apps Intro [leApp x0 (.bvar 0),bleApp bl x0 (.bvar 0),apps (.const 176 []) [x0,.bvar 0]])
    (T := .app Dec (leApp x0 y1)) (d := 1) (l := L) (typeN s.le) i3
    (by simp [Expr.fvb,leApp,bleApp,apps,Intro,N,x0,y1,Core.Families.Example.Natural.N]) ⟨by simp [Expr.lbr,leApp,bleApp,apps,Intro,N,x0,Core.Families.Example.Natural.N],rfl⟩
    (by simp [agrees,Example.bind,Dec,leApp,apps,N,x0,y1]) (by decide)
  exact lamCheck (Γ := G) (D := N)
    (b := .lam N (apps Intro [leApp (.bvar 1) (.bvar 0),bleApp bl (.bvar 1) (.bvar 0),apps (.const 176 []) [.bvar 1,.bvar 0]]))
    (T := .pi N (.app Dec (leApp x0 (.bvar 0)))) (d := 0) (l := L) (typeN s.le) l1
    (by simp [Expr.fvb,leApp,bleApp,apps,Intro,N,x0,Core.Families.Example.Natural.N]) ⟨by simp [Expr.lbr,leApp,bleApp,apps,Intro,N,Core.Families.Example.Natural.N],by simp [Expr.lbr,Dec,leApp,apps,N,x0,Example.bind,Core.Families.Example.Natural.N]⟩
    (by simp [agrees,Example.bind,Dec,leApp,apps,N,x0]) (by decide)


theorem decLeStep {auth : Point → Prop} (s : DecSlots bl G) (fresh : Fresh G 177) (matched : auth (decLePoint bl)) :
    PointStep auth G (decLePoint bl) (publishPoint G (decLePoint bl)) := by
  refine .admit fresh matched ⟨rfl,rfl,by simp [decLePoint,decLeType,Dec,leApp,apps,exprLpb,lpb,Core.Families.Example.Natural.N]⟩
    L (formedDecLe s) ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [decLePoint,decLeValue,Dec,Intro,leApp,bleApp,apps,exprLpb,lpb,Core.Families.Example.Natural.N]⟩,
    decLeType,checkedDecLe s,.inl rfl⟩

end VLean.TermAdmission.NatDec
