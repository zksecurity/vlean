/- The exported modulus matcher analyzes its first major in Nat.casesOn.
   Its named pattern computes to the constructor in the successor branch. -/
import Proof.TermAdmission.NatModuloNamedPattern
import Proof.TermAdmission.NatDivisionHelper

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatModuloMatch
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull betaStepRow)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitnessCases (NatSlots checkN checkS checkZ)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatModuloNamedPattern (applyPattern eq typedEq)
open NatDivPoint (zeroTerm)

private abbrev u : Level := .param 0
private abbrev P : Expr := .sort .zero
def mTyAt (w : Level) : Expr := .pi N (.pi N (.sort w))
private def eqN (x y : Expr) := eq L N x y
private def np (a b e : Expr) := applyPattern L N a b e
def leftAt (m : Expr) : Expr := .pi N (apps m [zeroTerm,.bvar 0])
def rightAt (m : Expr) : Expr :=
  .pi N (.pi N (.pi (eqN (.bvar 1) (.app S (.bvar 0))) (.pi N
    (apps m [np (.bvar 3) (.app S (.bvar 2)) (.bvar 1),.bvar 0]))))
def typeAt (w : Level) : Expr :=
  .pi (mTyAt w) (.pi N (.pi N (.pi (leftAt (.bvar 3)) (.pi (rightAt (.bvar 7))
    (apps (.bvar 4) [.bvar 3,.bvar 2])))))
private def eqRefl (a : Expr) := apps (.const 171 [L]) [N,a]
def value : Expr :=
  .lam (mTyAt u) (.lam N (.lam N (.lam (leftAt (.bvar 3)) (.lam (rightAt (.bvar 7))
    (apps (.const 11 [u])
      [.lam N (apps (.bvar 5) [.bvar 0,.bvar 3]),
       .bvar 3,.app (.bvar 1) (.bvar 2),
       .lam N (apps (.bvar 1) [.app S (.bvar 0),.bvar 0,eqRefl (.app S (.bvar 0)),.bvar 3])])))))
def point : Point := ⟨137,ConLeche.natModName.str "match_1",1,typeAt u,.definition value⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  recf : NatAddGo.RecFacts G
  numeral : NatWitnessOfNat.NumeralSlots G
  zeroTyped : Core.Check G.1 G.2 zeroTerm N
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  refl : G.1.constType 171 1 (NatDivMatch.eqReflAt u) 0
  cases : G.1.constType 11 1 NatAddWitnessCases.casesType 0
  pattern : NatModuloNamedPattern.RedReads G
  zeroAddr : G.1.natCtorAddress 1 = some false
  zeroElim : G.1.eliminator 1 = false

private def m := Expr.fvar 0 (mTyAt u)
private def x := Expr.fvar 1 N
private def y := Expr.fvar 2 N
private def z := Expr.fvar 5 N
private def succE (a : Expr) := Expr.app S a
private def lft := Expr.fvar 3 (leftAt m)
private def rgt := Expr.fvar 4 (rightAt m)
private def motive := Expr.lam N (apps m [.bvar 0,y])
private def rightBranch := Expr.lam N (apps rgt [succE (.bvar 0),.bvar 0,eqRefl (succE (.bvar 0)),y])
private def body := apps (.const 11 [u]) [motive,x,.app lft y,rightBranch]

private theorem fx (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem sortAt (G : Context) (w : Level) : Core.Check G.1 G.2 (.sort w) (.sort (.succ w)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

local macro "modLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param)

theorem typeLevels (w : Level) : LInstS (typeAt u) [w] (typeAt w) := by
  unfold typeAt mTyAt; modLevels

private theorem reflLevels : LInstS (NatDivMatch.eqReflAt u) [L] (NatDivMatch.eqReflAt L) := by
  unfold NatDivMatch.eqReflAt; modLevels

private theorem typeM {G : Context} :
    Core.Check G.1 G.2 m (mTyAt u) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem mSort {G : Context} {a b : Expr} (ta : Core.Check G.1 G.2 a N)
    (tb : Core.Check G.1 G.2 b N) (ha : a.lbr = 0) (hb : b.lbr = 0) :
    Core.Check G.1 G.2 (apps m [a,b]) (.sort u) := by
  have t := appCheck (Γ := G) (A := N) (B := .pi N (.sort u)) typeM ta ha (by decide)
    ⟨by simp [Expr.lbr,m,mTyAt,N,ha],rfl⟩
  exact appCheck (Γ := G) (A := N) (B := .sort u) t tb hb (by decide)
    ⟨by simp [Expr.lbr,m,mTyAt,N,ha,hb],rfl⟩

private theorem succTyped {G : Context} (s : Slots G) (i : Nat) :
    Core.Check G.1 G.2 (succE (.fvar i N)) N :=
  appCheck (Γ := G) (B := N) (checkS s.nat) (fx G i) rfl (by decide) ⟨rfl,rfl⟩

private theorem patternTyped {G : Context} (s : Slots G) {a b h : Expr}
    (ta : Core.Check G.1 G.2 a N) (tb : Core.Check G.1 G.2 b N)
    (th : Core.Check G.1 G.2 h (eqN a b))
    (ca : a.lbr = 0) (cb : b.lbr = 0) (ch : h.lbr = 0) :
    Core.Check G.1 G.2 (np a b h) N := by
  have p : Core.Check G.1 G.2 (.const 133 [L]) (NatModuloNamedPattern.patternTypeAt L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.pattern.ty (NatModuloNamedPattern.typeLevels L) ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := _) p (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := N) (B := _) f₁ ta ca (by decide)
    ⟨by simp [Expr.lbr,ca,N],by simp [Expr.lbr,N,ca,plug,apps,eq,NatAddGo.plugClosed _ ca]⟩
  have f₃ := appCheck (Γ := G) (A := N) (B := .pi (eqN a (.bvar 0)) N) f₂ tb cb
    (by simp [eqN,eq,apps,Expr.lbr,N,ca])
    ⟨by simp [Expr.lbr,N,ca,cb],by simp [Expr.lbr,ca,cb,N,eqN,eq,apps,plug,NatAddGo.plugClosed _ ca]⟩
  have f₃' : Core.Check G.1 G.2 (apps (.const 133 [L]) [N,a,b]) (.pi (eqN a b) N) := by
    simpa [apps,eqN,eq,plug,N,NatAddGo.plugClosed _ ca] using f₃
  exact appCheck (Γ := G) (A := eqN a b) (B := N) f₃' th ch (by decide)
    ⟨by simp [Expr.lbr,N,apps,ca,cb,ch],rfl⟩

private theorem reflTyped {G : Context} (s : Slots G) (i : Nat) :
    Core.Check G.1 G.2 (eqRefl (succE (.fvar i N))) (eqN (succE (.fvar i N)) (succE (.fvar i N))) := by
  have p : Core.Check G.1 G.2 (.const 171 [L]) (NatDivMatch.eqReflAt L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.refl reflLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := .sort L) (B := _) p (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := eqN (.bvar 0) (.bvar 0)) f (succTyped s i)
    rfl (by decide) ⟨rfl,rfl⟩

private theorem motiveFormed {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (mTyAt u) (.sort (.max L (.succ u))) := by
  have h : LIMaxS L (.succ u) (.max L (.succ u)) :=
    .limax_pos _ _ _ rfl (by familyMaxFact)
  have p := piAt (Γ := G) (d := 6) (checkN s.nat) (sortAt G u) h
    (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (checkN s.nat) p
    (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl))) (by decide) (by decide) rfl rfl

private theorem leftFormed {G : Context} (s : Slots G) : Core.Check G.1 G.2 (leftAt m) (.sort u) :=
  piAt (Γ := G) (d := 5) (checkN s.nat) (mSort s.zeroTyped (fx G 5) rfl rfl)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

private theorem rightFormed {G : Context} (s : Slots G) : Core.Check G.1 G.2 (rightAt m) (.sort u) := by
  let a := Expr.fvar 5 N
  let b := Expr.fvar 6 N
  let e := Expr.fvar 7 (eqN a (succE b))
  have p := typedEq s.eq L (checkN s.nat) (fx G 5) (succTyped s 6) rfl rfl rfl
  have te : Core.Check G.1 G.2 e (eqN a (succE b)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have pat := patternTyped s (fx G 5) (succTyped s 6) te rfl rfl rfl
  have f₈ := piAt (Γ := G) (d := 8) (checkN s.nat) (mSort pat (fx G 8) rfl rfl)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have f₇ := piAt (Γ := G) (d := 7) p f₈ (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have f₆ := piAt (Γ := G) (d := 6) (checkN s.nat) f₇ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (checkN s.nat) f₆ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

def matchSort : Level := .imax (.max L (.succ u)) u

theorem formed {G : Context} (s : Slots G) : HasSort G (typeAt u) matchSort := by
  have mark : LIMaxS (.max L (.succ u)) u matchSort := by
    unfold matchSort
    apply LIMaxS.limax_plain <;> first | rfl | (intro h; cases h) | familyDistinctFact
  have f₄ := piAt (Γ := G) (d := 4) (rightFormed s) (mSort (fx G 1) (fx G 2) rfl rfl)
    (.limax_same _) (by decide) (by decide) rfl rfl
  have f₃ := piAt (Γ := G) (d := 3) (leftFormed s) f₄ (.limax_same _) (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := G) (d := 2) (checkN s.nat) f₃ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := G) (d := 1) (checkN s.nat) f₂ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (motiveFormed s) f₁ mark (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem mShape (G : Context) (args : List Expr) :
    Shape G.1 (apps m args) := by
  have build (e : Expr) (old more : List Expr) (sp : Spine e m old) :
      Spine (apps e more) m (old ++ more) := by
    induction more generalizing e old with
    | nil => simpa [apps] using sp
    | cons h t ih =>
      simpa [apps,List.append_assoc] using ih (.app e h) (old ++ [h]) (.spine_app _ _ _ _ sp)
  exact .shape_other _ m args (by simpa using build m [] args (.spine_head _ (fun _ _ h => nomatch h))) trivial

private theorem toMotive {G : Context} (a : Expr) (ca : a.lbr = 0) :
    Core.DefEq G.1 G.2 (apps m [a,y]) (.app motive a) true := by
  have left : (apps m [a,y]).lbr = 0 := by simp [apps,m,mTyAt,y,N,Expr.lbr,ca]
  have right : (Expr.app motive a).lbr = 0 := by simp [motive,m,mTyAt,y,N,apps,Expr.lbr,ca]
  have forward : Core.Red G.1 G.2 (.app motive a) (apps m [a,y]) :=
    betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,motive,m,mTyAt,y,apps,ca,Expr.lbr]) ⟨right,left⟩
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false forward (fun h => nomatch h) (fun _ => rfl)
      (fun _ => mShape G [a,y]) ⟨right,left,.inr rfl⟩)) ⟨left,right,.inr rfl⟩)

private theorem numConv {G : Context} (s : Slots G) : Core.DefEq G.1 G.2 Z zeroTerm true := by
  have red : Core.Red G.1 G.2 zeroTerm Z :=
    NatAddGo.redTrans (NatWitnessOfNat.numeralRed s.numeral 0)
      (baseFull (.red_nat_zero NaturalLiteral.zeroLiteral 1 0 _ rfl s.zeroAddr s.nat.zero ⟨rfl,rfl⟩))
      ⟨rfl,rfl⟩
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_const _ 1 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.zeroElim
        (fun _ _ => by decide) (fun _ => by decide)) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

private theorem npConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (np (succE z) (succE z) (eqRefl (succE z))) (succE z) true := by
  have r : Core.Red G.1 G.2 (np (succE z) (succE z) (eqRefl (succE z))) (succE z) :=
    NatModuloNamedPattern.reduces s.pattern L rfl rfl rfl rfl
  have c : primitiveClass G.1 (succE z) = 15 := by simp [primitiveClass,succE,z,S,s.recf.succClass]
  exact baseFull (.defeq_red_ev _ _ _ (succE z) z N N N .zero true true false false r
    (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h) (fun h => (h ⟨rfl,rfl⟩).elim)
    (.inl rfl) (.inl (NatAddGo.natSafeFvar s.recf 5 N))
    (fun h => by rw [c] at h; contradiction)
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl)
    (.inl rfl) (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)

private theorem underM {G : Context} {a b : Expr} (ac : a.lbr = 0) (bc : b.lbr = 0)
    (h : Core.DefEq G.1 G.2 a b true) : Core.DefEq G.1 G.2 (apps m [a,y]) (apps m [b,y]) true := by
  have step : Core.DefEq G.1 G.2 (.app m a) (.app m b) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun bad => (bad rfl).elim) (fun _ => h)
      (mShape G [a]) (mShape G [b]) ⟨by simp [Expr.lbr,m,mTyAt,N,ac],by simp [Expr.lbr,m,mTyAt,N,bc],.inr rfl⟩)
  exact baseFull (.defeq_app _ _ _ _ true true (fun _ => step) (fun bad => (bad rfl).elim)
    (mShape G [a,y]) (mShape G [b,y])
    ⟨by simp [apps,Expr.lbr,m,mTyAt,N,y,ac],by simp [apps,Expr.lbr,m,mTyAt,N,y,bc],.inr rfl⟩)

private theorem toMotiveWith {G : Context} (a b : Expr) (ca : a.lbr = 0) (cb : b.lbr = 0)
    (e : Core.DefEq G.1 G.2 b a true) :
    Core.DefEq G.1 G.2 (apps m [a,y]) (.app motive b) true := by
  have h : (apps m [b,y]).lbr = 0 := by simp [apps,Expr.lbr,m,mTyAt,N,y,cb]
  have i : (apps m [a,y]).lbr = 0 := by simp [apps,Expr.lbr,m,mTyAt,N,y,ca]
  have j : (Expr.app motive b).lbr = 0 := by simp [motive,apps,Expr.lbr,m,mTyAt,N,y,cb]
  have r : Core.Red G.1 G.2 (.app motive b) (apps m [b,y]) :=
    betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,motive,m,mTyAt,y,apps,cb,Expr.lbr]) ⟨j,h⟩
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true r (fun _ => underM cb ca e)
      (fun z => nomatch z) (fun z => nomatch z) ⟨j,i,.inr rfl⟩)) ⟨i,j,.inr rfl⟩)

private theorem rightTyped {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 rightBranch (.pi N (apps m [np (succE (.bvar 0))
      (succE (.bvar 0)) (eqRefl (succE (.bvar 0))),y])) := by
  let sz := succE z
  have tr : Core.Check G.1 G.2 rgt (rightAt m) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := N) (B := _) tr (succTyped s 5) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := N) (B := _) f₁ (fx G 5) rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (A := eqN sz sz) (B := _) f₂ (reflTyped s 5) rfl (by decide) ⟨rfl,rfl⟩
  have f₄ : Core.Check G.1 G.2 (apps rgt [sz,z,eqRefl sz,y]) (apps m [np sz sz (eqRefl sz),y]) :=
    appCheck (Γ := G) (A := N) (B := apps m [np sz sz (eqRefl sz),.bvar 0]) f₃ (fx G 2)
      rfl (by decide) ⟨rfl,rfl⟩
  have rb : Core.Check G.1 G.2 rightBranch (.pi N (apps m [np (succE (.bvar 0))
      (succE (.bvar 0)) (eqRefl (succE (.bvar 0))),y])) :=
    lamCheck (Γ := G) (d := 5) (D := N) (T := apps m [np sz sz (eqRefl sz),y]) (b := apps rgt [succE (.bvar 0),.bvar 0,eqRefl (succE (.bvar 0)),y])
      (checkN s.nat) (by exact f₄) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,apps,np,applyPattern,eqRefl,succE,m,mTyAt,y,N,S,sz,z]) (by decide)
  exact rb

private theorem rightConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2
      (.pi N (apps m [np (succE (.bvar 0)) (succE (.bvar 0)) (eqRefl (succE (.bvar 0))),y]))
      (.pi N (.app motive (succE (.bvar 0)))) true :=
  piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (toMotiveWith _ _ rfl rfl (baseFull (.defeq_symm _ _ true true (npConv s) ⟨rfl,rfl,.inr rfl⟩)))

private theorem checkedBody {G : Context} (s : Slots G) : Core.Check G.1 G.2 body (.app motive x) := by
  have tc : Core.Check G.1 G.2 (.const 11 [u]) NatAddWitnessCases.casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases NatAddWitnessCases.MatchOne.casesLevels ⟨rfl,rfl⟩)
  have tm : Core.Check G.1 G.2 motive (NatAddWitnessCases.mTy) :=
    lamCheck (Γ := G) (d := 5) (D := N) (b := apps m [.bvar 0,y]) (T := .sort u)
      (checkN s.nat) (mSort (fx G 5) (fx G 2) rfl rfl) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have tl : Core.Check G.1 G.2 lft (leftAt m) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have low : Core.Check G.1 G.2 (.app lft y) (apps m [zeroTerm,y]) :=
    appCheck (Γ := G) (A := N) (B := apps m [zeroTerm,.bvar 0]) tl (fx G 2) rfl (by decide) ⟨rfl,rfl⟩
  have f₁ := appCheck (Γ := G) (A := NatAddWitnessCases.mTy) (B := _) tc tm rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := N) (B := _) f₁ (fx G 1) rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheckC (Γ := G) (A := .app motive Z) (A' := apps m [zeroTerm,y]) (B := _)
    f₂ low (fun _ => toMotiveWith _ _ rfl rfl (numConv s)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := .pi N (.app motive (succE (.bvar 0))))
    (A' := .pi N (apps m [np (succE (.bvar 0)) (succE (.bvar 0)) (eqRefl (succE (.bvar 0))),y]))
    (B := .app motive x) f₃ (rightTyped s) (fun _ => rightConv s) rfl (by decide) ⟨rfl,rfl⟩

private def b₄ := Example.bind 4 0 body
private def b₃ := Example.bind 3 0 (.lam (rightAt m) b₄)
private def b₂ := Example.bind 2 0 (.lam (leftAt m) b₃)
private def b₁ := Example.bind 1 0 (.lam N b₂)
private def b₀ := Example.bind 0 0 (.lam N b₁)

private def inferred : Expr :=
  .pi (mTyAt u) (.pi N (.pi N (.pi (leftAt (.bvar 3)) (.pi (rightAt (.bvar 7))
    (.app (.lam N (apps (.bvar 5) [.bvar 0,.bvar 3])) (.bvar 3))))))

private theorem inferredBody {G : Context} (s : Slots G) : Core.Check G.1 G.2 value inferred := by
  have b4 := lamCheck (Γ := G) (d := 4) (D := rightAt m) (b := b₄) (T := .app motive x)
    (rightFormed s) (by exact checkedBody s) (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,motive,x,m,apps,mTyAt,N,y,rightAt,leftAt,np,applyPattern,eqN,eq,succE,S,
        zeroTerm,NatWitnessOfNat.numeral]) (by decide)
  have b3 := lamCheck (Γ := G) (d := 3) (D := leftAt m) (b := b₃) (leftFormed s) (by exact b4)
    (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,motive,x,m,apps,mTyAt,N,y,rightAt,leftAt,np,applyPattern,eqN,eq,succE,S,
        zeroTerm,NatWitnessOfNat.numeral]) (by decide)
  have b2 := lamCheck (Γ := G) (d := 2) (D := N) (b := b₂) (checkN s.nat) (by exact b3)
    (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,motive,x,m,apps,mTyAt,N,y,rightAt,leftAt,np,applyPattern,eqN,eq,succE,S,
        zeroTerm,NatWitnessOfNat.numeral]) (by decide)
  have b1 := lamCheck (Γ := G) (d := 1) (D := N) (b := b₁) (checkN s.nat) (by exact b2)
    (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,motive,x,m,apps,mTyAt,N,y,rightAt,leftAt,np,applyPattern,eqN,eq,succE,S,
        zeroTerm,NatWitnessOfNat.numeral]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := mTyAt u) (b := b₀) (motiveFormed s) (by exact b1)
    (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,motive,x,m,apps,mTyAt,N,y,rightAt,leftAt,np,applyPattern,eqN,eq,succE,S,
        zeroTerm,NatWitnessOfNat.numeral]) (by decide)

private theorem converts {G : Context} : Converts G inferred (typeAt u) := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact baseFull (.defeq_symm _ _ true true (toMotive x rfl) ⟨rfl,rfl,.inr rfl⟩)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 137)
    (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ matchSort (formed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : value = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,inferred,inferredBody s,converts⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 2 => some ConLeche.natSuccName
  | 11 => some (ConLeche.natName.str "casesOn")
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 133 => some (.str .anonymous "namedPattern")
  | 170 => some ConLeche.eqName
  | 171 => some (.str ConLeche.eqName "refl")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatModuloMatch
