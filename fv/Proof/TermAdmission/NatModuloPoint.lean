/- The exported modulus root matches zero and successor, then branches on
   the order test, calling the admitted modCore at most once. -/
import Proof.TermAdmission.NatModuloMatch
import Proof.TermAdmission.NatModuloBranch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatModuloPoint
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N S L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatDec (leApp)
open NatDivPoint (zeroTerm divType)
open Core.Primitive Core.Arithmetic
open NaturalLiteral (zeroLiteral oneLiteral boundedOne)

private abbrev P : Expr := .sort .zero
private def eqN (x y : Expr) := NatModuloNamedPattern.eq L N x y
private def motive : Expr := .lam N (.lam N N)
private def low : Expr := .lam N zeroTerm
private def it (a b : Expr) : Expr :=
  apps (.const 132 [L])
    [N,leApp b a,apps (.const 177 []) [b,a],apps (.const 136 []) [a,b],a]
private def high : Expr :=
  .lam N (.lam N (.lam (eqN (.bvar 1) (.app S (.bvar 0))) (.lam N (it (.bvar 3) (.bvar 0)))))
def value : Expr :=
  .lam N (.lam N (apps (.const 137 [L]) [motive,.bvar 1,.bvar 0,low,high]))
def point : Point := ⟨138,ConLeche.natModName,0,divType,.definition value⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  order : NatDec.LtSlots 21 G
  zeroTyped : Core.Check G.1 G.2 zeroTerm N
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  ite : G.1.constType 132 1 NatModuloBranch.iteType 0
  core : G.1.constType 136 0 divType 0
  cases : G.1.constType 137 1 (NatModuloMatch.typeAt (.param 0)) 0
  natElim : G.1.eliminator 0 = false
  natClass : G.1.natOpClass 0 = 0

private def x := Expr.fvar 0 N
private def y := Expr.fvar 1 N
private def a := Expr.fvar 2 N
private def b := Expr.fvar 5 N

private theorem typeVar (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private def iteAt : Expr :=
  .pi (.sort L) (.pi P (.pi (.app (.const 162 []) (.bvar 0)) (.pi (.bvar 2) (.pi (.bvar 3) (.bvar 4)))))

private theorem iteLevels : LInstS NatModuloBranch.iteType [L] iteAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstLS.linstls_param

private theorem typeIt {G : Context} (s : Slots G) : Core.Check G.1 G.2 (it a b) N := by
  have canonC := fixedConst s.core rfl rfl rfl
  have a₁ := appCheck (Γ := G) (A := N) (B := .pi N N) canonC (typeVar G 2) rfl (by decide) ⟨rfl,rfl⟩
  have result := appCheck (Γ := G) (A := N) (B := N) a₁ (typeVar G 5) rfl (by decide) ⟨rfl,rfl⟩
  have prop := NatDec.typeLe s.order.dec.le (typeVar G 5) (typeVar G 2) rfl rfl
  have decC := fixedConst s.order.decLe rfl rfl rfl
  have d₁ := appCheck (Γ := G) (A := N) (B := _) decC (typeVar G 5) rfl (by decide) ⟨rfl,rfl⟩
  have d₂ := appCheck (Γ := G) (A := N) (B := _) d₁ (typeVar G 2) rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (.const 132 [L]) iteAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ite iteLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := _) g (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := P) (B := _) f₁ prop rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (A := .app (.const 162 []) (leApp b a)) (B := _) f₂ d₂ rfl (by decide) ⟨rfl,rfl⟩
  have f₄ := appCheck (Γ := G) (A := N) (B := .pi N N) f₃ result rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := N) f₄ (typeVar G 2) rfl (by decide) ⟨rfl,rfl⟩

private def hTy : Expr := .pi N (.pi N (.pi (eqN (.bvar 1) (.app S (.bvar 0))) (.pi N N)))

private theorem typeHigh {G : Context} (s : Slots G) : Core.Check G.1 G.2 high hTy := by
  let e := eqN a (.app S (.fvar 3 N))
  have succ := appCheck (Γ := G) (A := N) (B := N) (NatAddWitnessCases.checkS s.nat)
    (typeVar G 3) rfl (by decide) ⟨rfl,rfl⟩
  have prop := NatModuloNamedPattern.typedEq s.eq L (checkN s.nat) (typeVar G 2) succ rfl rfl rfl
  have q₅ := lamCheck (Γ := G) (D := N) (d := 5) (b := Example.bind 5 0 (it a b)) (checkN s.nat)
    (by exact typeIt s) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  have q₄ := lamCheck (Γ := G) (D := e) (d := 4) (b := .lam N (Example.bind 5 0 (it a b))) prop
    (by exact q₅) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  have q₃ := lamCheck (Γ := G) (D := N) (d := 3)
    (b := Example.bind 3 0 (.lam e (.lam N (Example.bind 5 0 (it a b))))) (checkN s.nat)
    (by exact q₄) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,e,eqN,NatModuloNamedPattern.eq,apps,a,S,N]) (by decide)
  exact lamCheck (Γ := G) (D := N) (d := 2)
    (b := Example.bind 2 0 (.lam N (Example.bind 3 0 (.lam e (.lam N (Example.bind 5 0 (it a b))))))) (checkN s.nat)
    (by exact q₃) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,e,eqN,NatModuloNamedPattern.eq,apps,a,S,N]) (by decide)

private theorem typeMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motive (NatModuloMatch.mTyAt L) := by
  have m₁ := lamCheck (Γ := G) (D := N) (d := 3) (b := N) (checkN s.nat) (checkN s.nat)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  exact lamCheck (Γ := G) (D := N) (d := 2) (b := .lam N N) (checkN s.nat) (by exact m₁)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)

private theorem shapeN {G : Context} (s : Slots G) : Shape G.1 N :=
  .shape_const _ 0 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.natElim
    (fun no _ => (no s.natClass).elim) (fun _ => by decide)

private theorem fromMot {G : Context} (s : Slots G) (a b : Expr) (ca : a.lbr = 0) (cb : b.lbr = 0)
    (mode : Bool) : Core.DefEq G.1 G.2 (apps motive [a,b]) N mode := by
  have h : (apps motive [a,b]).lbr = 0 := by simp [apps,motive,N,Expr.lbr,ca,cb]
  exact baseFull (.defeq_red _ _ _ true mode false
    (NatDivMatch.redMot2 (by simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,motive,apps,N,Expr.lbr,ca,cb]) rfl)
    (fun bad => nomatch bad) (fun _ => rfl) (fun _ => shapeN s) ⟨h,rfl,.inr rfl⟩)

private theorem toMot {G : Context} (s : Slots G) (a b : Expr) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.DefEq G.1 G.2 N (apps motive [a,b]) true :=
  baseFull (.defeq_symm _ _ true true (fromMot s a b ca cb true)
    ⟨rfl,by simp [apps,motive,N,Expr.lbr,ca,cb],.inr rfl⟩)

private theorem convLow {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (.pi N N) (NatModuloMatch.leftAt motive) true :=
  piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (toMot s zeroTerm (.fvar 2 N) rfl rfl)

private theorem convHigh {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 hTy (NatModuloMatch.rightAt motive) true := by
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact toMot s _ _ rfl rfl

private def body := apps (.const 137 [L]) [motive,x,y,low,high]
private def inferred : Expr := .pi N (.pi N (apps motive [.bvar 1,.bvar 0]))

private theorem typeBody {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 body (apps motive [x,y]) := by
  have c : Core.Check G.1 G.2 (.const 137 [L]) (NatModuloMatch.typeAt L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases (NatModuloMatch.typeLevels L) ⟨rfl,rfl⟩)
  have lowTyped : Core.Check G.1 G.2 low (.pi N N) :=
    lamCheck (Γ := G) (D := N) (d := 2) (b := zeroTerm) (checkN s.nat) s.zeroTyped
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  have f₁ := appCheck (Γ := G) (A := NatModuloMatch.mTyAt L) (B := _) c (typeMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := N) (B := _) f₁ (typeVar G 0) rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (A := N) (B := _) f₂ (typeVar G 1) rfl (by decide) ⟨rfl,rfl⟩
  have f₄ := appCheckC (Γ := G) (A := NatModuloMatch.leftAt motive) (A' := .pi N N) (B := _) f₃
    lowTyped (fun _ => convLow s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := NatModuloMatch.rightAt motive) (A' := hTy) (B := apps motive [x,y]) f₄
    (typeHigh s) (fun _ => convHigh s) rfl (by decide) ⟨rfl,rfl⟩

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 value inferred := by
  have f := lamCheck (Γ := G) (D := N) (d := 1) (b := Example.bind 1 0 body) (checkN s.nat)
    (by exact typeBody s) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,apps,motive,x,y,N]) (by decide)
  exact lamCheck (Γ := G) (D := N) (d := 0) (b := Example.bind 0 0 (.lam N (Example.bind 1 0 body))) (checkN s.nat)
    (by exact f) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,apps,motive,x,y,N]) (by decide)

private theorem converts {G : Context} (s : Slots G) : Converts G inferred divType := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact fromMot s x y rfl rfl true

theorem step {G : Context} {prior : List Declaration} (s : Slots G)
    (fresh : Fresh G 138) (auth : Reserved.pointMatches (canonical prior) point = true) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  refine .admit fresh (fun _ => auth) ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed s.nat) ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : value = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,inferred,checked s,converts s⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 2 => some ConLeche.natSuccName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 74 => some (.str (.str .anonymous "LE") "le")
  | 75 => some (.str .anonymous "instLENat")
  | 132 => some (.str .anonymous "ite")
  | 136 => some (ConLeche.natName.str "modCore")
  | 137 => some (ConLeche.natModName.str "match_1")
  | 170 => some ConLeche.eqName
  | 177 => some (ConLeche.natName.str "decLe")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

private def reads : ReadFlags := ⟨false,false⟩
private theorem skips (l : Literal) : reads.skips l.expr l.expr l.expr := by
  intro b _; cases b <;> rfl
private theorem steps (G : Context) (l : Literal) : reads.steps (Core.Red G.1 G.2) l.expr l.expr l.expr := by
  intro b h; cases b <;> contradiction

theorem modZero (G : Context) :
    Core.Red (publishPoint G point).1 (publishPoint G point).2 (app₂ 138 (.natLit 1) (.natLit 0)) (.natLit 1) :=
  baseFull (.red_nat_mod_zero 138 0 divType oneLiteral.expr zeroLiteral.expr oneLiteral.expr zeroLiteral.expr
    oneLiteral zeroLiteral oneLiteral boundedOne rfl (.inr ⟨rfl,rfl,rfl⟩)
    reads reads (steps _ _) (skips _) (steps _ _) (skips _) rfl rfl ⟨rfl,rfl⟩)

theorem modOne (G : Context) :
    Core.Red (publishPoint G point).1 (publishPoint G point).2 (app₂ 138 (.natLit 1) (.natLit 1)) (.natLit 0) := by
  have prod : NatProduct oneLiteral.digits oneLiteral.digits oneLiteral.digits := by
    refine .nat_product_small (by decide) (by decide) (by decide) ?_
    exact ⟨1,0,1,0,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
  have s₁ : Sum oneLiteral zeroLiteral oneLiteral := .nat_add_snoc 0 false false .nat_add_nil (by decide)
  have s₂ : Sum zeroLiteral oneLiteral oneLiteral := .nat_add_snoc 0 false false .nat_add_nil (by decide)
  exact baseFull (.red_nat_mod 138 0 divType oneLiteral.expr oneLiteral.expr oneLiteral.expr oneLiteral.expr
    oneLiteral oneLiteral zeroLiteral oneLiteral zeroLiteral oneLiteral oneLiteral
    (by unfold natBounded; decide) rfl (.inr ⟨rfl,rfl,rfl⟩) reads reads (steps _ _) (skips _) (steps _ _) (skips _)
    (by decide) prod s₁ s₂ rfl ⟨rfl,rfl⟩)

end VLean.TermAdmission.NatModuloPoint
