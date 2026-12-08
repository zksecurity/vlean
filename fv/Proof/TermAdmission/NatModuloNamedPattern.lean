/- The exact polymorphic namedPattern wrapper. A pattern equation is a
   checked argument, while the result is its right-hand named value. -/
import Proof.TermAdmission.WitnessTheoremProxy
import Proof.TermAdmission.NatAddWitnessGo

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatModuloNamedPattern
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev P : Expr := .sort .zero
private def A : Expr := .fvar 0 (.sort u)
private def x : Expr := .fvar 1 A
private def y : Expr := .fvar 2 A

def eq (v : Level) (α a b : Expr) := apps (.const 170 [v]) [α,a,b]
def patternTypeAt (v : Level) : Expr :=
  .pi (.sort v) (.pi (.bvar 0) (.pi (.bvar 1) (.pi (eq v (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 3))))
def patternValueAt (v : Level) : Expr :=
  .lam (.sort v) (.lam (.bvar 0) (.lam (.bvar 1) (.lam (eq v (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 1))))
def point : Point := ⟨133,.str .anonymous "namedPattern",1,patternTypeAt u,.definition (patternValueAt u)⟩

private def eqTypeAt (v : Level) := Expr.pi (.sort v) (.pi (.bvar 0) (.pi (.bvar 1) P))

local macro "levelsNamedPattern" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

private theorem eqLevels (v : Level) : LInstS QuotientPackage.eqType [v] (eqTypeAt v) := by levelsNamedPattern
theorem typeLevels (v : Level) : LInstS (patternTypeAt u) [v] (patternTypeAt v) := by levelsNamedPattern
theorem valueLevels (v : Level) : LInstS (patternValueAt u) [v] (patternValueAt v) := by levelsNamedPattern

theorem typedEq {G : Context} (decl : G.1.constType 170 1 QuotientPackage.eqType 0) (v : Level)
    {α a b : Expr} (ta : Core.Check G.1 G.2 α (.sort v)) (ca : Core.Check G.1 G.2 a α) (cb : Core.Check G.1 G.2 b α)
    (clα : α.lbr = 0) (cla : a.lbr = 0) (clb : b.lbr = 0) :
    Core.Check G.1 G.2 (eq v α a b) P := by
  have hd : Core.Check G.1 G.2 (.const 170 [v]) (eqTypeAt v) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl decl (eqLevels v) ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (B := .pi (.bvar 0) (.pi (.bvar 1) P)) hd ta clα (by decide)
    ⟨clα,by simp [plug,Expr.lbr,clα]⟩
  have f₂ := appCheck (Γ := G) (B := .pi α P) f₁ ca cla (by simp [Expr.lbr,clα])
    ⟨by simp [Expr.lbr,clα,cla], by simp [Expr.lbr,clα,Example.plug,NatAddGo.plugClosed _ clα]⟩
  have f₂' : Core.Check G.1 G.2 (apps (.const 170 [v]) [α,a]) (.pi α P) := by
    simpa [apps,plug,NatAddGo.plugClosed _ clα] using f₂
  exact appCheck (Γ := G) (B := P) f₂' cb clb (by decide) ⟨by simp [apps,Expr.lbr,clα,cla,clb],rfl⟩

private theorem typeA (G : Context) : Core.Check G.1 G.2 A (.sort u) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeX (G : Context) : Core.Check G.1 G.2 x A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeY (G : Context) : Core.Check G.1 G.2 y A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formed {G : Context} (decl : G.1.constType 170 1 QuotientPackage.eqType 0) :
    ∃ k, HasSort G (patternTypeAt u) k := by
  have ty := typedEq decl u (typeA G) (typeX G) (typeY G) rfl rfl rfl
  have f₃ := piAt (Γ := G) (d := 3) ty (typeA G) (.limax_zero_l _) (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := G) (d := 2) (typeA G) f₃ (.limax_same _) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := G) (d := 1) (typeA G) f₂ (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) f₁
    (k := .imax (.succ u) u) (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem checked {G : Context} (decl : G.1.constType 170 1 QuotientPackage.eqType 0) :
    Core.Check G.1 G.2 (patternValueAt u) (patternTypeAt u) := by
  have ty := typedEq decl u (typeA G) (typeX G) (typeY G) rfl rfl rfl
  have h₃ := lamCheck (Γ := G) (d := 3) (D := eq u A x y) (b := y) ty (typeY G)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,A]) (by decide)
  have h₂ := lamCheck (Γ := G) (d := 2) (D := A) (b := .lam (eq u A x (.bvar 0)) (.bvar 1))
    (typeA G) h₃ (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,eq,apps,A,x,y]) (by decide)
  have h₁ := lamCheck (Γ := G) (d := 1) (D := A)
    (b := .lam A (.lam (eq u A (.bvar 1) (.bvar 0)) (.bvar 1))) (typeA G) h₂
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,eq,apps,A,x,y]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := .sort u)
    (b := .lam (.bvar 0) (.lam (.bvar 1) (.lam (eq u (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 1))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) h₁ (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,eq,apps,A,x,y]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (d : G.1.constType 170 1 QuotientPackage.eqType 0)
    (fresh : Fresh G 133) (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed d
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : patternValueAt u = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,patternTypeAt u,checked d,.inl rfl⟩

def applyPattern (u : Level) (α a b h : Expr) := apps (.const 133 [u]) [α,a,b,h]

structure RedReads (G : Context) : Prop where
  ty : G.1.constType 133 1 (patternTypeAt u) 0
  value : G.1.constValue 133 (patternValueAt u) 0
  plain : G.1.natOpClass 133 = 0
  elim : G.1.eliminator 133 = false

theorem reduces {G : Context} (s : RedReads G) (v : Level) {α a b h : Expr}
    (cα : α.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) (ch : h.lbr = 0) :
    Core.Red G.1 G.2 (applyPattern v α a b h) b := by
  have delta : Core.Red G.1 G.2 (.const 133 [v]) (patternValueAt v) :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.elim s.value s.ty (valueLevels v) ⟨rfl,rfl⟩)
  have f₁ := baseFull (.red_app _ _ α delta ⟨cα,by simp [Expr.lbr,cα,patternValueAt,eq,apps]⟩)
  have f₂ := baseFull (.red_app _ _ a f₁ ⟨by simp [Expr.lbr,cα,ca],by simp [Expr.lbr,cα,ca,patternValueAt,eq,apps]⟩)
  have f₃ := baseFull (.red_app _ _ b f₂ ⟨by simp [Expr.lbr,cα,ca,cb],
    by simp [Expr.lbr,cα,ca,cb,patternValueAt,eq,apps]⟩)
  have f₄ : Core.Red G.1 G.2 (applyPattern v α a b h) (apps (patternValueAt v) [α,a,b,h]) :=
    baseFull (.red_app _ _ h f₃ ⟨by simp [Expr.lbr,cα,ca,cb,ch,applyPattern,apps],
      by simp [Expr.lbr,cα,ca,cb,ch,patternValueAt,eq,apps]⟩)
  have beta : Core.Red G.1 G.2 (apps (patternValueAt v) [α,a,b,h]) b :=
    Recursive.betaChainRow (k := 3) (by
      simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,patternValueAt,eq,apps,
        Expr.lbr,cα,ca,cb,ch,NatAddGo.openClosed _ cα,NatAddGo.openClosed _ ca,NatAddGo.openClosed _ cb]) cb
  exact NatAddGo.redTrans f₄ beta ⟨by simp [Expr.lbr,cα,ca,cb,ch,applyPattern,apps],cb⟩

private def reference : Reserved.History := fun i =>
  if i = 170 then some ConLeche.eqName else none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatModuloNamedPattern
