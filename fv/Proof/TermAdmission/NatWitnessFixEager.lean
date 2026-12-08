/- WellFounded.Nat.eager forces its input before main recursion. The
   exported conditional has the same value in both branches. -/
import Proof.TermAdmission.NatWitnessDecEqAlias
import Proof.TermAdmission.NatModuloBranch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessFixEager
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open EqualityElimination (lamCheck)
open BoolWitness (choice right)

private abbrev P : Expr := .sort .zero
def eqB (x y : Expr) := NatModuloNamedPattern.eq L choice x y
def dec (p : Expr) := Expr.app (.const 162 []) p
def ite (p d x y : Expr) := apps (.const 132 [L]) [N,p,d,x,y]

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  boolType : G.1.constType 15 0 (.sort L) 0
  bTrue : G.1.constType 17 0 choice 0
  beq : G.1.constType 26 0 (.pi N (.pi N choice)) 0
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  ite : G.1.constType 132 1 NatModuloBranch.iteType 0
  bInst : G.1.constType 195 0 (NatWitnessDecEqAlias.instanceType true) 0
  bSlots : NatWitnessDecEqAlias.InstanceSlots true G

private def iteAt : Expr :=
  .pi (.sort L) (.pi P (.pi (dec (.bvar 0)) (.pi (.bvar 2) (.pi (.bvar 3) (.bvar 4)))))
private theorem iteLevels : LInstS NatModuloBranch.iteType [L] iteAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstLS.linstls_param

theorem typedIte {G : Context} (s : Slots G) {p d x y : Expr}
    (tp : Core.Check G.1 G.2 p P) (td : Core.Check G.1 G.2 d (dec p))
    (tx : Core.Check G.1 G.2 x N) (ty : Core.Check G.1 G.2 y N)
    (cp : p.lbr = 0) (cd : d.lbr = 0) (cx : x.lbr = 0) (cy : y.lbr = 0) :
    Core.Check G.1 G.2 (ite p d x y) N := by
  have c : Core.Check G.1 G.2 (.const 132 [L]) iteAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ite iteLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := _) c (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := P) (B := .pi (dec (.bvar 0)) (.pi N (.pi N N))) f₁ tp
    cp (by decide) ⟨by simp [Expr.lbr,N,cp],by simp [Expr.lbr,dec,N,plug,cp]⟩
  have ft : Core.Check G.1 G.2 (apps (.const 132 [L]) [N,p]) (.pi (dec p) (.pi N (.pi N N))) := f₂
  have f₃ := appCheck (Γ := G) (A := dec p) (B := .pi N (.pi N N)) ft td
    cd (by decide) ⟨by simp [apps,Expr.lbr,N,cp,cd],rfl⟩
  have f₄ := appCheck (Γ := G) (A := N) (B := .pi N N) f₃ tx cx (by decide)
    ⟨by simp [apps,Expr.lbr,N,cp,cd,cx],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := N) f₄ ty cy (by decide)
    ⟨by simp [apps,Expr.lbr,N,cp,cd,cx,cy],rfl⟩

private theorem appCheckR {f x A B T : Expr} {Γ : Context}
    (fn : Core.Check Γ.1 Γ.2 f T) (hr : Core.Red Γ.1 Γ.2 T (.pi A B))
    (arg : Core.Check Γ.1 Γ.2 x A) (bx : x.lbr = 0) (bb : B.lbr ≤ 1)
    (cl : closedPair (.app f x) (plug [x] 0 B)) : Core.Check Γ.1 Γ.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inr hr) arg (fun h => (h rfl).elim)
    (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem typedBoolDec {G : Context} (s : Slots G) {a b : Expr}
    (ta : Core.Check G.1 G.2 a choice) (tb : Core.Check G.1 G.2 b choice) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (apps (.const 195 []) [a,b]) (dec (eqB a b)) := by
  have c : Core.Check G.1 G.2 (.const 195 []) (NatWitnessDecEqAlias.instanceType true) :=
    fixedConst s.bInst rfl rfl rfl
  have f := appCheckR (Γ := G) (A := choice) (B := .pi choice (dec (eqB (.bvar 1) (.bvar 0))))
    c (NatWitnessDecEqAlias.instanceRed s.bSlots) ta ca (by decide)
    ⟨ca,by simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,choice,plug,ca,dec]⟩
  have f' : Core.Check G.1 G.2 (.app (.const 195 []) a) (.pi choice (dec (eqB a (.bvar 0)))) := f
  have g := appCheck (Γ := G) (A := choice) (B := dec (eqB a (.bvar 0))) f' tb cb
    (by simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,choice,ca,dec])
    ⟨by simp [Expr.lbr,ca,cb],by
      simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,choice,plug,ca,cb,dec,NatAddGo.plugClosed _ ca]⟩
  simpa [apps,eqB,NatModuloNamedPattern.eq,dec,plug,choice,NatAddGo.plugClosed _ ca] using g

private def subject := Expr.fvar 0 N
private def test (x : Expr) := apps (.const 26 []) [x,x]
private def body (x : Expr) := ite (eqB (test x) right) (apps (.const 195 []) [test x,right]) x x

def name : ConLeche.Name := .str (.str (.str .anonymous "WellFounded") "Nat") "eager"
def point : Point := ⟨235,name,0,.pi N N,.definition (.lam N (body (.bvar 0)))⟩

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 (.lam N (body (.bvar 0))) (.pi N N) := by
  have x : Core.Check G.1 G.2 subject N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have r : Core.Check G.1 G.2 right choice := fixedConst s.bTrue rfl rfl rfl
  have f := appCheck (Γ := G) (A := N) (B := .pi N choice) (fixedConst s.beq rfl rfl rfl) x
    rfl (by decide) ⟨rfl,rfl⟩
  have t : Core.Check G.1 G.2 (test subject) choice :=
    appCheck (Γ := G) (A := N) (B := choice) f x rfl (by decide) ⟨rfl,rfl⟩
  have c := NatModuloNamedPattern.typedEq s.eq L (fixedConst s.boolType rfl rfl rfl) t r rfl rfl rfl
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := body (.bvar 0)) (T := N) (checkN s.nat)
    (typedIte s c (typedBoolDec s t r rfl rfl) x x rfl rfl rfl rfl)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G)
    (fresh : Fresh G 235) (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  have formed : HasSort G (.pi N N) L :=
    ⟨_,piCheck (Γ := G) (A := N) (B := N) (checkN s.nat) (checkN s.nat) (.limax_same _) rfl,.inl rfl⟩
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L formed ?_ (fun _ h => nomatch h)
  intro body' h
  obtain rfl : Expr.lam N (body (.bvar 0)) = body' := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 17 => some ConLeche.boolTrueName
  | 26 => some ConLeche.natBeqName
  | 132 => some (.str .anonymous "ite")
  | 170 => some ConLeche.eqName
  | 195 => some (.str .anonymous "instDecidableEqBool")
  | _ => none

theorem authenticated : Reserved.pointMatches hist point = true := by decide

end VLean.TermAdmission.NatWitnessFixEager
