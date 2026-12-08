/- The exported Nat.zero_le proof, with its course-of-values helper at
   universe zero. The successor branch uses the first field of PProd.{0,1}. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatPropMatcher
import Proof.TermAdmission.StringWitnessListBelowAt
import Proof.TermAdmission.NatDivisionLeReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatZeroLeReal
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitnessCases (checkN checkS checkZ fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatLeFamily (leAt)
open NatDec (leApp)
open NatAddGo (belowAt residualAt)
open NatBeqMatch (Un checkUn)
open NatPredMatch (zeroNum)

def name := ConLeche.natName.str "zero_le"
def proofTy (x : Expr) := leApp zeroNum x
def motive : Expr := .lam N (proofTy (.bvar 0))
def bel (x : Expr) := belowAt .zero motive x
def family (x : Expr) := Expr.pi (bel x) (proofTy x)
def helperType : Expr := .pi N (.pi (bel (.bvar 0)) (proofTy (.bvar 1)))
def choice := Expr.lam N (.pi (bel (.bvar 0)) (proofTy (.bvar 1)))
def zeroBody : Expr := .lam Un (.lam (bel Z) (.app (.const 66 []) zeroNum))
def succBody : Expr := .lam N (.lam (bel (.app S (.bvar 0)))
  (apps (.const 67 []) [zeroNum,.bvar 1,.proj 7 0 (.bvar 0)]))
def helperValue (m : Nat) : Expr :=
  .lam N (.lam (bel (.bvar 0))
    (apps (.const m []) [choice,.bvar 1,zeroBody,succBody,.bvar 0]))
def helperPoint (i m : Nat) : Point :=
  ⟨i,name.str "_f",0,helperType,.definition (helperValue m)⟩
def theoremType := Expr.pi N (proofTy (.bvar 0))
def theoremValue (i : Nat) : Expr := .lam N (apps (.const 14 [.zero]) [motive,.bvar 0,.const i []])
def theoremPoint (i helper : Nat) : Point := ⟨i,name,0,theoremType,.theoremDecl (theoremValue helper)⟩

structure Reads (G : Context) : Prop where
  basis : NatPredMatch.Slots G
  order : NatDivisionLeReads.Reads G
  refl : G.1.constType 66 0 NatLeFamily.reflType 0
  next : G.1.constType 67 0 NatLeFamily.stepType 0
  below : NatAddGo.BelowFacts G
  recur : NatAddGo.RecFacts G
  prod : StringListBelowAt.ProdSlots G
  brec : G.1.constType 14 1 NatAddBrecOn.brecType 0

variable {G : Context}
private def x (i : Nat) := Expr.fvar i N
private theorem lbrX (i : Nat) : (x i).lbr = 0 := rfl
private theorem xTy (i : Nat) : Core.Check G.1 G.2 (x i) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem propTy (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (proofTy e) (.sort .zero) :=
  NatDec.typeLe s.order.typing (NatPredMatch.checkZeroNum s.basis) he rfl cl

theorem motiveTy (s : Reads G) : Core.Check G.1 G.2 motive NatPropMatch.mTy :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := proofTy (.bvar 0)) (T := .sort .zero)
    (checkN s.basis.nat) (propTy s (xTy 0) rfl) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem belowLevel : LInstLS NatAddBelow.resultLevel [.zero] L :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl)
    (.linstls_param _ _ _ (.lget_last [] _ _ rfl)) (.lmax_zero_r _)

private theorem belowLevels : LInstS NatAddBelow.declType [.zero] (.pi NatPropMatch.mTy (.pi N (.sort L))) := by
  refine .linsts_pi _ _ _ _ _ rfl ?_ (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl belowLevel))
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))

theorem belowTy (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (bel e) (.sort L) := by
  have b : Core.Check G.1 G.2 (.const 10 [.zero]) (.pi NatPropMatch.mTy (.pi N (.sort L))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.below.declared belowLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := NatPropMatch.mTy) (B := .pi N (.sort L))
    b (motiveTy s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := .sort L) f he cl (by decide)
    ⟨by simp [bel,belowAt,Expr.lbr,cl,motive,proofTy,leApp,apps,NatOrderUnfold.leApp,zeroNum,NatWitnessOfNat.numeral,N],rfl⟩

private theorem familyTy (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (family e) (.sort .zero) := by
  have l1 : (bel e).lbr = 0 := by
    simp [bel,belowAt,Expr.lbr,cl,motive,proofTy,leApp,apps,NatOrderUnfold.leApp,zeroNum,NatWitnessOfNat.numeral,N]
  have l2 : (proofTy e).lbr = 0 := by
    simp [proofTy,leApp,apps,NatOrderUnfold.leApp,Expr.lbr,cl,zeroNum,NatWitnessOfNat.numeral,N]
  refine piCheck (Γ := G) (A := bel e) (B := proofTy e) (belowTy s he cl) ?_ (.limax_zero_r _) ?_
  · rw [NatAddGo.plugClosed _ l2 _]
    exact propTy s he cl
  · simp [Expr.lbr,l1,l2]

theorem helperFormed (s : Reads G) : HasSort G helperType .zero := by
  exact ⟨_,piCheck (Γ := G) (A := N) (B := .pi (bel (.bvar 0)) (proofTy (.bvar 1)))
    (checkN s.basis.nat) (familyTy s (xTy 0) rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem choiceTy (s : Reads G) : Core.Check G.1 G.2 choice NatPropMatch.mTy :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := .pi (bel (.bvar 0)) (proofTy (.bvar 1))) (T := .sort .zero)
    (checkN s.basis.nat) (familyTy s (xTy 0) rfl) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private abbrev pprodProof (i : Nat) := Expr.app motive (x i)
private abbrev sx (i : Nat) := Expr.app S (x i)
private abbrev pack (i j : Nat) := Expr.fvar j (bel (sx i))

theorem belowProj (s : Reads G) (i j : Nat) :
    Core.Check G.1 G.2 (.proj 7 0 (pack i j)) (pprodProof i) := by
  have p := NatAddGo.belowSuccFvar s.below s.recur .zero L belowLevel (p := motive) rfl i N
  exact StringListBelowAt.firstField s.prod .zero L L L (.lmax_zero_r _) (.lmax_same _) rfl
    (b := residualAt .zero L motive (x i)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inr p) rfl rfl rfl


private theorem shapeProof (s : Reads G) (e : Expr) : Shape G.1 (proofTy e) := by
  exact NatAddGo.shapeConst (IotaWitness.spine 74 [.zero] [N,.const 75 [],zeroNum,e])
    s.order.leUnfold.projElim s.order.leUnfold.projClass

private theorem toProp (s : Reads G) {e : Expr} (cl : e.lbr = 0) :
    Core.DefEq G.1 G.2 (.app motive e) (proofTy e) true := by
  have p : (proofTy e).lbr = 0 := by
    simp [proofTy,leApp,apps,NatOrderUnfold.leApp,Expr.lbr,cl,zeroNum,NatWitnessOfNat.numeral,N]
  have app0 : (Expr.app motive e).lbr = 0 := by simp [Expr.lbr,cl,show motive.lbr = 0 from rfl]
  have b : Core.Red G.1 G.2 (.app motive e) (proofTy e) := by
    have openBody := plugCorrect [e] (by simp [arrayLbr,cl]) (proofTy (.bvar 0)) 0 (by change (proofTy (.bvar 0)).lbr ≤ 1; decide)
    have openEq : plug [e] 0 (proofTy (.bvar 0)) = proofTy e := by
      simp [proofTy,leApp,NatOrderUnfold.leApp,apps,zeroNum,NatWitnessOfNat.numeral,
        Core.Families.Example.Natural.N,plug]
    rw [openEq] at openBody
    exact baseFull (.red_beta _ _ _ _ openBody ⟨app0,p⟩)
  exact baseFull (.defeq_red _ _ _ true true false b (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeProof s e) ⟨app0,p,.inr rfl⟩)



private theorem numEqZero (s : Reads G) : Core.DefEq G.1 G.2 zeroNum Z true :=
  baseFull (.defeq_red _ _ _ true true true (NatPredMatch.redZeroNum s.basis)
    (fun _ => baseFull (.defeq_const 1 [] [] true true (fun _ => rfl) .lvleqa_nil ⟨rfl,rfl,.inr rfl⟩))
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)

private theorem eqZero (s : Reads G) : Core.DefEq G.1 G.2 (leAt zeroNum zeroNum) (proofTy Z) true := by
  let f := Expr.app (.const 65 []) zeroNum
  have cmp : Core.DefEq G.1 G.2 (leAt zeroNum zeroNum) (leAt zeroNum Z) true :=
    baseFull (.defeq_app f zeroNum f Z true true (fun h => (h rfl).elim) (fun _ => numEqZero s)
      (NatDivisionLeReads.shapeNatLe s.order zeroNum zeroNum)
      (NatDivisionLeReads.shapeNatLe s.order zeroNum Z) ⟨rfl,rfl,.inr rfl⟩)
  have tail : Core.DefEq G.1 G.2 (leAt zeroNum Z) (leAt zeroNum zeroNum) true :=
    NatDivLtSucc.symm cmp rfl rfl
  exact NatDivLtSucc.symm (NatDivisionLeReads.leTo s.order rfl rfl rfl tail) rfl rfl

private theorem eqSucc (s : Reads G) :
    Core.DefEq G.1 G.2 (leAt zeroNum (sx 3)) (proofTy (sx 3)) true :=
  NatDivLtSucc.symm (NatDivisionLeReads.leEqLe s.order (x := zeroNum) (y := sx 3) rfl rfl) rfl rfl

local macro "agreesZeroLe" : tactic => `(tactic|
  simp [agrees,bel,belowAt,leAt,NatLeFamily.F,motive,proofTy,leApp,NatOrderUnfold.leApp,
    zeroNum,NatWitnessOfNat.numeral,NatBeqMatch.Un,x,sx,N,S,Z,apps])

private theorem baseChecked (s : Reads G) :
    Core.Check G.1 G.2 zeroBody (.pi Un (.pi (bel Z) (leAt zeroNum zeroNum))) := by
  have direct := appCheck (Γ := G) (A := N) (B := leAt (.bvar 0) (.bvar 0))
    (fixedConst s.refl rfl rfl rfl) (NatPredMatch.checkZeroNum s.basis)
    rfl (by decide) ⟨rfl,rfl⟩
  have inn := lamCheck (Γ := G) (d := 4) (D := bel Z) (T := leAt zeroNum zeroNum)
    (b := .app (.const 66 []) zeroNum) (belowTy s (checkZ s.basis.nat) rfl)
    direct (by decide) ⟨rfl,rfl⟩ (by agreesZeroLe) (by decide)
  exact lamCheck (Γ := G) (d := 3) (D := Un) (T := .pi (bel Z) (leAt zeroNum zeroNum))
    (b := .lam (bel Z) (.app (.const 66 []) zeroNum)) (checkUn s.basis.units)
    inn (by decide) ⟨rfl,rfl⟩ (by agreesZeroLe) (by decide)

private theorem xS (s : Reads G) (i : Nat) : Core.Check G.1 G.2 (sx i) N :=
  NatLeFamily.succChecked s.basis.nat.succ (xTy i) rfl

private theorem succChecked (s : Reads G) :
    Core.Check G.1 G.2 succBody (.pi N (.pi (bel (.app S (.bvar 0))) (leAt zeroNum (.app S (.bvar 1))))) := by
  have p := belowProj s 3 4
  have a := appCheck (Γ := G) (A := N)
    (B := .pi N (.pi (leAt (.bvar 1) (.bvar 0)) (leAt (.bvar 2) (.app S (.bvar 1)))))
    (fixedConst s.next rfl rfl rfl) (NatPredMatch.checkZeroNum s.basis) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (A := N)
    (B := .pi (leAt zeroNum (.bvar 0)) (leAt zeroNum (.app S (.bvar 1))))
    a (xTy 3) rfl (by decide) ⟨rfl,rfl⟩
  have conv : Core.DefEq G.1 G.2 (pprodProof 3) (leAt zeroNum (x 3)) true := by
    refine baseFull (.defeq_red _ _ _ true true true ?_ (fun _ => NatDivisionLeReads.leEqLe s.order rfl rfl)
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)
    exact Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := proofTy (.bvar 0))
      rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheckC (Γ := G) (A := leAt zeroNum (x 3)) (A' := pprodProof 3)
    (B := leAt zeroNum (sx 3)) b p (fun _ => conv) rfl (by decide) ⟨rfl,rfl⟩
  have inn := lamCheck (Γ := G) (d := 4) (D := bel (sx 3)) (T := leAt zeroNum (sx 3))
    (b := apps (.const 67 []) [zeroNum,x 3,.proj 7 0 (.bvar 0)])
    (belowTy s (xS s 3) rfl) c (by decide) ⟨rfl,rfl⟩ (by agreesZeroLe) (by decide)
  exact lamCheck (Γ := G) (d := 3) (D := N) (T := .pi (bel (sx 3)) (leAt zeroNum (sx 3)))
    (b := .lam (bel (.app S (.bvar 0))) (apps (.const 67 []) [zeroNum,.bvar 1,.proj 7 0 (.bvar 0)]))
    (checkN s.basis.nat) inn (by decide) ⟨rfl,rfl⟩ (by agreesZeroLe) (by decide)


private theorem choiceBeta {e : Expr} (cl : e.lbr = 0) :
    Core.Red G.1 G.2 (.app choice e) (family e) := by
  let body := Expr.pi (bel (.bvar 0)) (proofTy (.bvar 1))
  have eq : plug [e] 0 body = family e := by
    simp [body,choice,family,bel,belowAt,proofTy,leApp,NatOrderUnfold.leApp,apps,motive,
      NatAddGo.plugClosed [e] (show motive.lbr = 0 from rfl),zeroNum,NatWitnessOfNat.numeral,N,plug]
  have inst := plugCorrect [e] (by simp [arrayLbr,cl]) body 0 (by change body.lbr ≤ 1; decide)
  rw [eq] at inst
  exact baseFull (.red_beta _ _ _ _ inst
    ⟨by change max choice.lbr e.lbr = 0; rw [cl,show choice.lbr = 0 from rfl]; rfl,
     by simp [family,bel,belowAt,proofTy,leApp,NatOrderUnfold.leApp,apps,
       Expr.lbr,cl,show motive.lbr = 0 from rfl,show zeroNum.lbr = 0 from rfl,N]⟩)

private theorem choiceConv {e tail : Expr} (cl : e.lbr = 0) (cTail : tail.lbr = 0)
    (last : Core.DefEq G.1 G.2 (family e) tail true) :
    Core.DefEq G.1 G.2 (.app choice e) tail true :=
  baseFull (.defeq_red _ _ _ true true true (choiceBeta cl) (fun _ => last)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by change max choice.lbr e.lbr = 0; rw [cl,show choice.lbr = 0 from rfl]; rfl,cTail,.inr rfl⟩)

private theorem baseConv (s : Reads G) :
    Core.DefEq G.1 G.2 (.pi Un (.pi (bel Z) (leAt zeroNum zeroNum))) (.pi Un (.app choice Z)) true := by
  have pp := piDefEq (Γ := G) (d := 4) (A := bel Z) (S := proofTy Z) (T := leAt zeroNum zeroNum)
    (mode := true) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (NatDivLtSucc.symm (eqZero s) rfl rfl)
  exact piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm (choiceConv (e := Z) rfl rfl pp) rfl rfl)

private theorem succConv (s : Reads G) :
    Core.DefEq G.1 G.2 (.pi N (.pi (bel (.app S (.bvar 0))) (leAt zeroNum (.app S (.bvar 1)))))
      (.pi N (.app choice (.app S (.bvar 0)))) true := by
  have pp := piDefEq (Γ := G) (d := 4) (A := bel (sx 3)) (S := proofTy (sx 3)) (T := leAt zeroNum (sx 3))
    (mode := true) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (NatDivLtSucc.symm (eqSucc s) rfl rfl)
  exact piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm (choiceConv (e := sx 3) rfl rfl pp) rfl rfl)


theorem helperChecked (s : Reads G) {m : Nat} (mt : G.1.constType m 0 NatPropMatch.matchType 0) :
    Core.Check G.1 G.2 (helperValue m) helperType := by
  let ea := Expr.pi Un (.app choice Z)
  let es := Expr.pi N (.app choice (.app S (.bvar 0)))
  have a := appCheck (Γ := G) (A := NatPropMatch.mTy)
    (B := .pi N (.pi NatPropMatch.h1T (.pi NatPropMatch.h2T (.app (.bvar 3) (.bvar 2)))))
    (fixedConst mt rfl rfl rfl) (choiceTy s) rfl (by decide)
    ⟨by change max 0 choice.lbr = 0; decide,rfl⟩
  have b := appCheck (Γ := G) (A := N) (B := .pi ea (.pi es (.app choice (.bvar 2))))
    a (xTy 0) rfl (by decide)
    ⟨by change max (max 0 choice.lbr) 0 = 0; decide,rfl⟩
  have c := appCheckC (Γ := G) (A := ea) (A' := .pi Un (.pi (bel Z) (leAt zeroNum zeroNum)))
    (B := .pi es (.app choice (x 0))) b (baseChecked s) (fun _ => baseConv s) rfl (by decide)
    ⟨by change max (max (max 0 choice.lbr) 0) zeroBody.lbr = 0; decide,rfl⟩
  have d := appCheckC (Γ := G) (A := es) (A' := .pi N (.pi (bel (.app S (.bvar 0))) (leAt zeroNum (.app S (.bvar 1)))))
    (B := .app choice (x 0)) c (succChecked s) (fun _ => succConv s) rfl (by decide)
    ⟨by change max (max (max (max 0 choice.lbr) 0) zeroBody.lbr) succBody.lbr = 0; decide,rfl⟩
  let n := x 0
  let h := Expr.fvar 1 (bel n)
  have hc : Core.Check G.1 G.2 h (bel n) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 (apps (.const m []) [choice,n,zeroBody,succBody,h]) (proofTy n) := by
    refine baseFull (.check_app _ _ _ (bel n) (proofTy n) (bel n) _ d (.inr (choiceBeta rfl))
      hc (fun h => (h rfl).elim) ?_ ?_)
    · exact plugCorrect [h] rfl _ 0 (by decide)
    · exact ⟨by change max (max (max (max (max 0 choice.lbr) 0) zeroBody.lbr) succBody.lbr) 0 = 0; decide,rfl⟩
  have inner := lamCheck (Γ := G) (d := 1) (D := bel n) (T := proofTy n)
    (b := apps (.const m []) [choice,n,zeroBody,succBody,.bvar 0])
    (belowTy s (xTy 0) rfl) body
    (by change max (bel n).fvb ((apps (.const 0 []) [choice,n,zeroBody,succBody,.bvar 0]).fvb) ≤ 1; decide)
    ⟨by change (Expr.lam (bel n) (apps (.const 0 []) [choice,n,zeroBody,succBody,.bvar 0])).lbr = 0; decide,rfl⟩
    (by dsimp only [n]; agreesZeroLe) (by decide)
  refine lamCheck (Γ := G) (d := 0) (D := N) (T := family n)
    (b := .lam (bel (.bvar 0)) (apps (.const m []) [choice,.bvar 1,zeroBody,succBody,.bvar 0]))
    (checkN s.basis.nat) inner ?_ ?_ (by dsimp only [n,family]; agreesZeroLe) (by decide)
  · change (helperValue 0).fvb ≤ 0
    decide
  · exact ⟨by change (helperValue 0).lbr = 0; decide,rfl⟩

theorem helperStep {i m : Nat} {auth : Point → Prop} (s : Reads G) (mt : G.1.constType m 0 NatPropMatch.matchType 0)
    (fresh : Fresh G i) (matched : auth (helperPoint i m)) :
    PointStep auth G (helperPoint i m) (publishPoint G (helperPoint i m)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb helperType ≤ 0; decide⟩ .zero (helperFormed s) ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨by change (helperValue 0).lbr = 0; decide,by change (helperValue 0).fvb = 0; decide,
      by change exprLpb (helperValue 0) ≤ 0; decide⟩,helperType,helperChecked s mt,.inl rfl⟩


private def bel0 (m y : Expr) := belowAt .zero m y
private def brecStep (m₁ m₂ : Expr) := Expr.pi N (.pi (bel0 m₁ (.bvar 0)) (.app m₂ (.bvar 1)))
def brecAtZero := Expr.pi NatPropMatch.mTy (.pi N
  (.pi (brecStep (.bvar 2) (.bvar 3)) (.app (.bvar 2) (.bvar 1))))

theorem brecLevels : LInstS NatAddBrecOn.brecType [.zero] brecAtZero := by
  unfold NatAddBrecOn.brecType brecAtZero NatAddBrecOn.stepType brecStep NatAddBrecOn.below bel0
    belowAt NatAddBelow.motiveTy NatPropMatch.mTy NatPropMatch.u Core.Families.Example.Natural.U
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _)
      (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem theoremFormed (s : Reads G) : HasSort G theoremType .zero :=
  ⟨_,piCheck (Γ := G) (A := N) (B := proofTy (.bvar 0))
    (checkN s.basis.nat) (propTy s (xTy 0) rfl) (.limax_zero_r _) rfl,.inl rfl⟩

private theorem brecStepConv (s : Reads G) :
    Core.DefEq G.1 G.2 helperType (brecStep motive motive) true := by
  have cmp :
      Core.DefEq G.1 G.2 (family (x 1)) (.pi (bel (x 1)) (.app motive (x 1))) true :=
    piDefEq (Γ := G) (A := bel (x 1)) (d := 2) (S := proofTy (x 1)) (T := .app motive (x 1))
      (by decide) (by decide) (by decide) (by decide) rfl rfl
      (NatDivLtSucc.symm (toProp s (e := x 1) rfl) rfl rfl)
  exact piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl cmp

theorem theoremChecked (s : Reads G) {helper : Nat} (hd : G.1.constType helper 0 helperType 0) :
    ∃ T, Core.Check G.1 G.2 (theoremValue helper) T ∧ Converts G T theoremType := by
  have head : Core.Check G.1 G.2 (.const 14 [.zero]) brecAtZero :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec brecLevels ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (A := NatPropMatch.mTy)
    (B := .pi N (.pi (brecStep (.bvar 2) (.bvar 3)) (.app (.bvar 2) (.bvar 1))))
    head (motiveTy s) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (A := N) (B := .pi (brecStep motive motive) (.app motive (.bvar 1)))
    a (xTy 0) rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheckC (Γ := G) (A := brecStep motive motive) (A' := helperType)
    (B := .app motive (x 0)) b (fixedConst hd rfl rfl rfl) (fun _ => brecStepConv s) rfl (by decide)
    ⟨rfl,rfl⟩
  have l := lamCheck (Γ := G) (d := 0) (D := N) (T := .app motive (x 0))
    (b := apps (.const 14 [.zero]) [motive,.bvar 0,.const helper []])
    (checkN s.basis.nat) c (by change (theoremValue 0).fvb ≤ 0; decide)
    ⟨by change (theoremValue 0).lbr = 0; decide,rfl⟩ (by agreesZeroLe) (by decide)
  exact ⟨_,l,.inr (piDefEq (Γ := G) (d := 0) (mode := false) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (toProp s (e := x 0) rfl))⟩

theorem theoremStep {i helper : Nat} {auth : Point → Prop} (s : Reads G) (hd : G.1.constType helper 0 helperType 0)
    (fresh : Fresh G i) (matched : auth (theoremPoint i helper)) :
    PointStep auth G (theoremPoint i helper) (publishPoint G (theoremPoint i helper)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb theoremType ≤ 0; decide⟩
    .zero (theoremFormed s) ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  obtain ⟨t,ck,conv⟩ := theoremChecked s hd
  exact ⟨⟨by change (theoremValue 0).lbr = 0; decide,by change (theoremValue 0).fvb = 0; decide,
      by change exprLpb (theoremValue 0) ≤ 0; decide⟩,t,ck,conv⟩

private def sourceNames : CoreSoundness.Names := ⟨fun i => match i with
  | 0 => ConLeche.natName
  | 1 => ConLeche.natZeroName
  | 2 => ConLeche.natSuccName
  | 7 => .str .anonymous "PProd"
  | 10 => ConLeche.natName.str "below"
  | 14 => ConLeche.natName.str "brecOn"
  | 22 => .str .anonymous "Unit"
  | 31 => (ConLeche.Name.str .anonymous "OfNat").str "ofNat"
  | 32 => .str .anonymous "instOfNatNat"
  | 66 => ConLeche.natName.str "le" |>.str "refl"
  | 67 => ConLeche.natName.str "le" |>.str "step"
  | 74 => (ConLeche.Name.str .anonymous "LE").str "le"
  | 75 => .str .anonymous "instLENat"
  | 940 => NatPropMatch.matchName false
  | 944 => name.str "_f"
  | _ => .num .anonymous i,.num .anonymous⟩

set_option maxRecDepth 100000 in
example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (name.str "_f")) =
      some (inputPoint sourceNames (helperPoint 944 940)) := by decide

set_option maxRecDepth 100000 in
example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains name) =
      some (inputPoint sourceNames (theoremPoint 945 944)) := by decide

end VLean.TermAdmission.NatZeroLeReal
