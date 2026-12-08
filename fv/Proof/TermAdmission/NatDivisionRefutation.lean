/- The Boolean refutation in Nat.div.go.match_1 reduces to False: the
   constructor indices reduce to 0 and 1, Nat.beq returns the pinned
   false constructor, and the Bool recursor chooses its first minor. -/
import Proof.TermAdmission.NatDivMatch
import Proof.TermAdmission.NatReflectsReduction
import Proof.TermAdmission.NatAddWitnessGo
import Proof.TermAdmission.NatBeqWitnessPoint

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatDivRefutation
open Core Core.Admission Core.Families Core.Arithmetic Core.Primitive
open Core.Recursive (baseFull betaChainRow)
open Core.Families.Example.Natural (N Z S L)
open CoreSoundness.IotaWitness (spine)
open NaturalLiteral (zeroLiteral oneLiteral)
open NatAddGo (RecFacts ZeroFacts redTrans)
open NatReflectsReduction (BoolColumns dispatchReduced)
open NatDec (ctorIdxValue ctorIdxType)

structure Slots (G : Context) : Prop where
  nat : RecFacts G
  zero : ZeroFacts G
  bool : BoolColumns G
  casesType : G.1.constType 11 1 NatAddWitnessCases.casesType 0
  casesValue : G.1.constValue 11 NatAddWitnessCases.casesValue 0
  casesClass : G.1.natOpClass 11 = 0
  casesElim : G.1.eliminator 11 = false
  idxType : G.1.constType 179 0 ctorIdxType 0
  idxValue : G.1.constValue 179 ctorIdxValue 0
  idxClass : G.1.natOpClass 179 = 0
  idxElim : G.1.eliminator 179 = false
  beqClass : G.1.natOpClass 26 = 8
  beqType : G.1.constType 26 0 NatBeqPoint.beqType 0
  boolFalse : G.1.boolCtorAddress 16 = some false
  boolFalseTy : G.1.constType 16 0 BoolWitness.choice 0
  falseClass : G.1.natOpClass 153 = 0
  falseElim : G.1.eliminator 153 = false

private def motive : Expr := .lam N N
private def step : Expr := .lam N (.natLit 1)
private def minor : Expr := .lam N (.lam (.app motive (.bvar 0)) (.app step (.bvar 1)))
private def iter (h : Expr) := apps (.const 11 [L]) [motive,h,.natLit 0,step]
private def recCall (h : Expr) := apps (.const 3 [L]) [motive,.natLit 0,minor,h]
private def casesAt : Expr :=
  .lam (.pi N (.sort L)) (.lam N (.lam (.app (.bvar 1) Z) (.lam (.pi N NatAddWitnessCases.sBody)
    (apps (.const 3 [L]) [.bvar 3,.bvar 1,
      .lam N (.lam (.app (.bvar 4) (.bvar 0)) (.app (.bvar 2) (.bvar 1))),.bvar 2]))))

private theorem levels : LInstS NatAddWitnessCases.casesValue [L] casesAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param

private theorem toRec {G : Context} (s : Slots G) {t : Expr} (ct : t.lbr = 0) :
    Core.Red G.1 G.2 (.app (.const 179 []) t) (recCall t) := by
  have d₁ : Core.Red G.1 G.2 (.const 179 []) ctorIdxValue :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.idxClass s.idxElim s.idxValue s.idxType
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have open₁ : Core.Red G.1 G.2 (.app (.const 179 []) t) (.app ctorIdxValue t) :=
    baseFull (.red_app _ _ _ d₁ ⟨ct,by simp [Expr.lbr,ctorIdxValue,N,NatDec.constMotive,apps,motive,step,ct]⟩)
  have b₁ : Core.Red G.1 G.2 (.app ctorIdxValue t) (iter t) :=
    Recursive.beta ct (a := N)
      (b := apps (.const 11 [L]) [motive,.bvar 0,.natLit 0,step]) (by decide)
      ⟨by simp [Expr.lbr,ctorIdxValue,N,NatDec.constMotive,apps,motive,step,ct],
        by simp [apps,motive,step,Expr.lbr,Recursive.openOne,N,ct]⟩
  have d₂ : Core.Red G.1 G.2 (.const 11 [L]) casesAt :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.casesClass s.casesElim s.casesValue s.casesType levels ⟨rfl,rfl⟩)
  have f₁ := baseFull (.red_app _ _ motive d₂ ⟨rfl,rfl⟩)
  have f₂ := baseFull (.red_app _ _ t f₁ ⟨ct,by simp [Expr.lbr,casesAt,motive,apps,N,Z,S,NatAddWitnessCases.sBody,ct]⟩)
  have f₃ := baseFull (.red_app _ _ (.natLit 0) f₂
    ⟨by simp [Expr.lbr,motive,N,ct],by simp [Expr.lbr,casesAt,motive,apps,N,Z,S,NatAddWitnessCases.sBody,ct]⟩)
  have open₂ : Core.Red G.1 G.2 (iter t) (apps casesAt [motive,t,.natLit 0,step]) :=
    baseFull (.red_app _ _ step f₃
      ⟨by simp [Expr.lbr,iter,motive,step,apps,N,ct],by simp [Expr.lbr,casesAt,motive,step,apps,N,Z,S,NatAddWitnessCases.sBody,ct]⟩)
  have b₂ : Core.Red G.1 G.2 (apps casesAt [motive,t,.natLit 0,step]) (recCall t) :=
    betaChainRow (k := 3) (by
      simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,apps,casesAt,motive,step,
        recCall,minor,Expr.lbr,N,Z,S,NatAddWitnessCases.sBody,NatAddGo.openClosed _ ct,ct])
      (by simp [recCall,apps,motive,minor,step,Expr.lbr,N,ct])
  have cl : closedPair (.app (.const 179 []) t) (recCall t) :=
    ⟨ct,by simp [recCall,apps,motive,minor,step,Expr.lbr,N,ct]⟩
  exact redTrans open₁ (redTrans b₁ (redTrans open₂ b₂
    ⟨by simp [iter,apps,motive,step,Expr.lbr,N,ct],cl.2⟩)
    ⟨by simp [ctorIdxValue,N,NatDec.constMotive,apps,motive,step,Expr.lbr,ct],cl.2⟩) cl

theorem idxZero {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.app (.const 179 []) Z) (.natLit 0) :=
  redTrans (toRec s rfl) (redTrans (NatAddGo.recZeroFires s.nat s.zero L (motive := motive)
    (zr := .natLit 0) (minor := minor) rfl rfl rfl)
    (betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

theorem idxSucc {G : Context} (s : Slots G) (i : Nat) :
    Core.Red G.1 G.2 (.app (.const 179 []) (.app S (.fvar i N))) (.natLit 1) :=
  redTrans (toRec s rfl) (redTrans (NatAddGo.recSuccFires s.nat L (motive := motive)
    (z := .natLit 0) (minor := minor) rfl rfl rfl rfl (NatAddGo.natSafeFvar s.nat i N))
    (betaChainRow (k := 6) rfl rfl) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

private def atZero := Expr.app (.const 179 []) Z
private def atSucc (i : Nat) := Expr.app (.const 179 []) (.app S (.fvar i N))
private def eqCall (i : Nat) := app₂ 26 atZero (atSucc i)
private def absent : ReadFlags := ⟨true,false⟩
private theorem steps {G : Context} {x : Expr} {n : Literal}
    (red : Core.Red G.1 G.2 x n.expr) : absent.steps (Core.Red G.1 G.2) x n.expr n.expr := by
  intro b hit
  cases b
  · exact red
  · contradiction
private theorem skips (x : Expr) (n : Literal) : absent.skips x n.expr n.expr := by
  intro b hit
  cases b
  · contradiction
  · rfl

theorem beqFalse {G : Context} (s : Slots G) (i : Nat) :
    Core.Red G.1 G.2 (eqCall i) BoolWitness.left :=
  baseFull (.red_nat_beq_less 26 0 NatBeqPoint.beqType atZero (atSucc i)
    zeroLiteral.expr oneLiteral.expr zeroLiteral oneLiteral s.beqClass s.beqType absent absent
    (steps (idxZero s)) (skips _ _) (steps (idxSucc s i)) (skips _ _) 16 0 BoolWitness.choice
    s.boolFalse s.boolFalseTy oneLiteral (by decide)
      (.nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨rfl,rfl⟩)

theorem reduces {G : Context} (s : Slots G) (i : Nat) :
    Core.Red G.1 G.2 (NatDivMatch.ncResult 150 26 Z (.app S (.fvar i N))) (.const 153 []) := by
  have h := dispatchReduced s.bool false (major := eqCall i) (f := .lam BoolWitness.choice (.sort .zero))
    (l := .const 153 []) (r := .const 150 []) (.inr (beqFalse s i)) rfl rfl rfl rfl
  exact redTrans h (betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩

theorem converts {G : Context} (s : Slots G) (i : Nat) :
    Core.DefEq G.1 G.2 (NatDivMatch.ncResult 150 26 Z (.app S (.fvar i N))) (.const 153 []) true :=
  baseFull (.defeq_red _ _ _ true true false (reduces s i) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 153 [] [] (spine 153 [] []) s.falseElim
      (fun h => (h s.falseClass).elim) (fun h => (by decide : (0 : Nat) ≠ 15) (s.falseClass.symm.trans h) |>.elim))
    ⟨rfl,rfl,.inr rfl⟩)

end VLean.TermAdmission.NatDivRefutation
