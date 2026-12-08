/- The exported `noConfusion_of_Nat.aux`: `fun x => Nat.brecOn.{0} (fun x => Bool.rec … (Nat.beq x x)) x aux._f`,
   with its course-of-values helper `aux._f` at universe zero. -/
import Proof.TermAdmission.NatZeroLeReal
import Proof.TermAdmission.NatDivisionBeqSucc
import Proof.TermAdmission.NatDivisionNoConfusion

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatAuxReal
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitnessCases (checkN checkS checkZ fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatAddGo (belowAt residualAt)
open NatBeqMatch (Un checkUn)
open NatBeqSucc (Mc motB FalseC TrueC)
open BoolWitness (choice left right recTy)

def proofTy (x : Expr) : Expr := Mc x x
def motive : Expr := .lam N (proofTy (.bvar 0))
def bel (x : Expr) := belowAt .zero motive x
def family (x : Expr) := Expr.pi (bel x) (proofTy x)
def helperType : Expr := .pi N (.pi (bel (.bvar 0)) (proofTy (.bvar 1)))
def choiceE : Expr := .lam N (.pi (bel (.bvar 0)) (proofTy (.bvar 1)))
def zeroBody : Expr := .lam Un (.lam (bel Z) (.const 151 []))
def succBody : Expr := .lam N (.lam (bel (.app S (.bvar 0))) (.proj 7 0 (.bvar 0)))
def helperValue (m : Nat) : Expr :=
  .lam N (.lam (bel (.bvar 0))
    (apps (.const m []) [choiceE,.bvar 1,zeroBody,succBody,.bvar 0]))
def auxName : ConLeche.Name :=
  (((((ConLeche.Name.str .anonymous "_private").str "Init").str "Prelude").num 0).str "noConfusion_of_Nat").str "aux"
def helperPoint (i m : Nat) : Point := ⟨i,auxName.str "_f",0,helperType,.definition (helperValue m)⟩
def auxType : Expr := .pi N (proofTy (.bvar 0))
def auxValue (i : Nat) : Expr := .lam N (apps (.const 14 [.zero]) [motive,.bvar 0,.const i []])
def auxPoint (i helper : Nat) : Point := ⟨i,auxName,0,auxType,.theoremDecl (auxValue helper)⟩

structure Reads (G : Context) : Prop where
  basis : NatPropMatch.Slots G
  beq : NatBeqSucc.Slots G
  below : NatAddGo.BelowFacts G
  prod : StringListBelowAt.ProdSlots G
  brec : G.1.constType 14 1 NatAddBrecOn.brecType 0
  falseTy : G.1.constType 153 0 (.sort .zero) 0
  trueTy : G.1.constType 150 0 (.sort .zero) 0
  trueIntro : G.1.constType 151 0 TrueC 0

variable {G : Context}

private abbrev P : Expr := .sort .zero

local macro "levelsIdentity" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

abbrev recTypeAt := Expr.pi (.pi choice (.sort L)) (.pi (.app (.bvar 0) left)
  (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))
theorem recLevels : LInstS recTy [L] recTypeAt := by levelsIdentity

theorem betaMotive (i : Nat) : Core.DefEq G.1 G.2 P (.app motB (.const i [])) true := by
  have red : Core.Red G.1 G.2 (.app motB (.const i [])) P := Recursive.betaStepRow rfl ⟨rfl,rfl⟩
  exact baseFull (.defeq_symm _ _ true true (baseFull (.defeq_red _ _ _ true true false red
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

theorem motBTy (s : Reads G) : Core.Check G.1 G.2 motB (.pi choice (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := choice) (b := P) (fixedConst s.beq.bool.former rfl rfl rfl)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ True.intro (by decide)

theorem tBeq (s : Reads G) {a b : Expr} (ca : Core.Check G.1 G.2 a N) (cb : Core.Check G.1 G.2 b N)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.Check G.1 G.2 (Primitive.app₂ 26 a b) choice := by
  have f₁ := appCheck (Γ := G) (B := .pi N choice) (fixedConst s.beq.beqType rfl rfl rfl) ca la (by decide)
    ⟨by simp [Expr.lbr,la],by simp [Example.plug,Expr.lbr,N,choice]⟩
  exact appCheck (Γ := G) (B := choice) f₁ cb lb (by decide)
    ⟨by simp [Primitive.app₂,Expr.lbr,la,lb],by simp [Example.plug,Expr.lbr,choice]⟩

theorem tMc (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (Mc e e) (.app motB (Primitive.app₂ 26 e e)) := by
  have hc : Core.Check G.1 G.2 (.const 18 [L]) recTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.beq.bool.recursor recLevels ⟨rfl,rfl⟩)
  have g := appCheck (Γ := G) (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
    (.pi choice (.app (.bvar 3) (.bvar 0))))) hc (motBTy s) rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheckC (Γ := G) (B := .pi (.app motB right) (.pi choice (.app motB (.bvar 0))))
    g (fixedConst s.falseTy rfl rfl rfl) (fun _ => betaMotive 16) rfl (by decide) ⟨rfl,rfl⟩
  have rr := appCheckC (Γ := G) (B := .pi choice (.app motB (.bvar 0))) h
    (fixedConst s.trueTy rfl rfl rfl) (fun _ => betaMotive 17) rfl (by decide) ⟨rfl,rfl⟩
  have t := tBeq s he he cl cl
  have l : (Primitive.app₂ 26 e e).lbr = 0 := by simp [Primitive.app₂,Expr.lbr,cl]
  exact appCheck (Γ := G) (B := .app motB (.bvar 0)) rr t l (by decide)
    ⟨by simp [Expr.lbr,l,NatBeqSucc.FalseC,NatBeqSucc.TrueC,motB,choice],by simp [Example.plug,Expr.lbr,l,motB,choice]⟩

private def x (i : Nat) := Expr.fvar i N
private theorem xTy (i : Nat) : Core.Check G.1 G.2 (x i) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem redToProp {e : Expr} (cl : e.lbr = 0) : Core.Red G.1 G.2 (.app motB (Primitive.app₂ 26 e e)) P :=
  Recursive.beta (s := G.1) (ds := G.2) (by simp [Primitive.app₂,Expr.lbr,cl]) (a := choice) (b := P) (by decide)
    ⟨by simp [Expr.lbr,motB,choice,Primitive.app₂,cl],by simp [Recursive.openOne,Expr.lbr]⟩

theorem piCheckR {A B t : Expr} {u v w : Level} (dom : Core.Check G.1 G.2 A (.sort u))
    (body : Core.Check G.1 G.2 (plug [.fvar (Expr.pi A B).fvb A] 0 B) t)
    (bs : t = .sort v ∨ Core.Red G.1 G.2 t (.sort v)) (imax : LIMaxS u v w) (bound : B.lbr ≤ 1)
    (cl : (Expr.pi A B).lbr = 0) : Core.Check G.1 G.2 (.pi A B) (.sort w) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (plugCorrect _ rfl _ _ bound) dom (.inl rfl) body bs imax ⟨cl,rfl⟩)

def motTyAct : Expr := .pi N (.app motB (Primitive.app₂ 26 (.bvar 0) (.bvar 0)))

theorem motiveTyAct (s : Reads G) : Core.Check G.1 G.2 motive motTyAct :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := proofTy (.bvar 0)) (T := .app motB (Primitive.app₂ 26 (x 0) (x 0)))
    (checkN s.basis.nat) (tMc s (xTy 0) rfl) (by decide) ⟨rfl,rfl⟩
    (by simp [Example.agrees,x,N,Core.Families.Example.Natural.N,motB,choice,Primitive.app₂,apps]) (by decide)

theorem motConv : Core.DefEq G.1 G.2 motTyAct NatPropMatch.mTy true :=
  piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (baseFull (.defeq_red _ _ _ true true false (redToProp (e := x 0) rfl) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨by decide,rfl,.inr rfl⟩))

private theorem belowLevels : LInstS NatAddBelow.declType [.zero] (.pi NatPropMatch.mTy (.pi N (.sort L))) := by
  refine .linsts_pi _ _ _ _ _ rfl ?_ (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl NatZeroLeReal.belowLevel))
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))

theorem belowTy (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (bel e) (.sort L) := by
  have b : Core.Check G.1 G.2 (.const 10 [.zero]) (.pi NatPropMatch.mTy (.pi N (.sort L))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.below.declared belowLevels ⟨rfl,rfl⟩)
  have f := appCheckC (Γ := G) (A := NatPropMatch.mTy) (A' := motTyAct) (B := .pi N (.sort L))
    b (motiveTyAct s) (fun _ => motConv) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := N) (B := .sort L) f he cl (by decide)
    ⟨by simp [bel,belowAt,Expr.lbr,cl,motive,proofTy,Mc,motB,apps,Primitive.app₂,N,choice,FalseC,TrueC,NatBeqSucc.FalseC,NatBeqSucc.TrueC],rfl⟩

theorem familyTy (s : Reads G) {e : Expr} (he : Core.Check G.1 G.2 e N) (cl : e.lbr = 0) :
    Core.Check G.1 G.2 (family e) (.sort .zero) := by
  have l1 : (bel e).lbr = 0 := by
    simp [bel,belowAt,Expr.lbr,cl,motive,proofTy,Mc,motB,apps,Primitive.app₂,N,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC]
  have l2 : (proofTy e).lbr = 0 := by
    simp [proofTy,Mc,apps,Primitive.app₂,Expr.lbr,cl,motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC]
  refine piCheckR (G := G) (A := bel e) (B := proofTy e) (belowTy s he cl) ?_ (.inr (redToProp cl)) (.limax_zero_r _) ?_ ?_
  · rw [NatAddGo.plugClosed _ l2 _]
    exact tMc s he cl
  · simp [Expr.lbr,l2]
  · simp [family,Expr.lbr,l1,l2]

theorem helperFormed (s : Reads G) : HasSort G helperType .zero :=
  ⟨_,piCheck (Γ := G) (A := N) (B := .pi (bel (.bvar 0)) (proofTy (.bvar 1)))
    (checkN s.basis.nat) (familyTy s (xTy 0) rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem choiceTy (s : Reads G) : Core.Check G.1 G.2 choiceE NatPropMatch.mTy :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := .pi (bel (.bvar 0)) (proofTy (.bvar 1))) (T := .sort .zero)
    (checkN s.basis.nat) (familyTy s (xTy 0) rfl) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private abbrev sx (i : Nat) := Expr.app S (x i)
private abbrev pack (i j : Nat) := Expr.fvar j (bel (sx i))

theorem belowProj (s : Reads G) (i j : Nat) :
    Core.Check G.1 G.2 (.proj 7 0 (pack i j)) (.app motive (x i)) := by
  have p := NatAddGo.belowSuccFvar s.below s.beq.recf .zero L NatZeroLeReal.belowLevel (p := motive) rfl i N
  exact StringListBelowAt.firstField s.prod .zero L L L (.lmax_zero_r _) (.lmax_same _) rfl
    (b := residualAt .zero L motive (x i)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inr p) rfl rfl rfl

local macro "agreesAux" : tactic => `(tactic|
  simp [agrees,bel,belowAt,motive,proofTy,Mc,motB,choice,FalseC,TrueC,NatBeqSucc.FalseC,NatBeqSucc.TrueC,
    apps,Primitive.app₂,N,S,Z,Un,NatBeqMatch.Un,x,sx,Core.Families.Example.Natural.N])

theorem redMotive {e : Expr} (cl : e.lbr = 0) : Core.Red G.1 G.2 (.app motive e) (proofTy e) := by
  have p : (proofTy e).lbr = 0 := by
    simp [proofTy,Mc,apps,Primitive.app₂,Expr.lbr,cl,motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC]
  have app0 : (Expr.app motive e).lbr = 0 := by
    simp [Expr.lbr,cl,motive,proofTy,Mc,apps,Primitive.app₂,motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC,N,Core.Families.Example.Natural.N]
  have openBody := plugCorrect [e] (by simp [arrayLbr,cl]) (proofTy (.bvar 0)) 0 (by change (proofTy (.bvar 0)).lbr ≤ 1; decide)
  have openEq : plug [e] 0 (proofTy (.bvar 0)) = proofTy e := by
    simp [proofTy,Mc,apps,Primitive.app₂,motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC,plug,
      NatAddGo.plugClosed [e] (show motB.lbr = 0 from rfl)]
  rw [openEq] at openBody
  exact baseFull (.red_beta _ _ _ _ openBody ⟨app0,p⟩)

theorem toPropN (s : Reads G) : Core.DefEq G.1 G.2 (.app motive (x 2)) (proofTy (x 2)) true := by
  have st := NatBeqSucc.stuckMc s.beq (NatBeqSucc.inferBeq s.beq (NatBeqSucc.inferN 2) (NatBeqSucc.inferN 2) rfl rfl)
    (NatBeqSucc.lhsRed s.beq) (NatBeqSucc.stuckT4 s.beq) (by decide)
  exact baseFull (.defeq_red_ev _ _ _ (proofTy (x 2)) (proofTy (x 2)) N N N .zero true true false false
    (redMotive (e := x 2) rfl) (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h)
    (fun h => (h ⟨rfl,rfl⟩).elim) (.inl rfl) (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩)
    (fun _ => baseFull (.normal_stuck _ 2 true (.inr rfl) st)) (fun h => nomatch h) (fun h => nomatch h)
    (fun h => nomatch h) (fun _ => rfl) (.inl rfl) (fun h => nomatch h) (fun h => nomatch h)
    ⟨by decide,by decide,.inr rfl⟩)

private theorem baseChecked (s : Reads G) :
    Core.Check G.1 G.2 zeroBody (.pi Un (.pi (bel Z) TrueC)) := by
  have inn := lamCheck (Γ := G) (d := 3) (D := bel Z) (T := TrueC) (b := .const 151 [])
    (belowTy s (checkZ s.basis.nat) rfl) (fixedConst s.trueIntro rfl rfl rfl) (by decide) ⟨rfl,rfl⟩
    (by agreesAux) (by decide)
  exact lamCheck (Γ := G) (d := 2) (D := Un) (T := .pi (bel Z) TrueC)
    (b := .lam (bel Z) (.const 151 [])) (checkUn s.basis.units)
    inn (by decide) ⟨rfl,rfl⟩ (by agreesAux) (by decide)

private theorem xS (s : Reads G) (i : Nat) : Core.Check G.1 G.2 (sx i) N :=
  NatLeFamily.succChecked s.basis.nat.succ (xTy i) rfl

private theorem succChecked (s : Reads G) :
    Core.Check G.1 G.2 succBody (.pi N (.pi (bel (.app S (.bvar 0))) (.app motive (.bvar 1)))) := by
  have p := belowProj s 2 3
  have inn := lamCheck (Γ := G) (d := 3) (D := bel (sx 2)) (T := .app motive (x 2))
    (b := .proj 7 0 (.bvar 0)) (belowTy s (xS s 2) rfl) p (by decide) ⟨rfl,rfl⟩ (by agreesAux) (by decide)
  exact lamCheck (Γ := G) (d := 2) (D := N) (T := .pi (bel (sx 2)) (.app motive (x 2)))
    (b := .lam (bel (.app S (.bvar 0))) (.proj 7 0 (.bvar 0))) (checkN s.basis.nat) inn (by decide) ⟨rfl,rfl⟩
    (by agreesAux) (by decide)

private theorem choiceBeta {e : Expr} (cl : e.lbr = 0) :
    Core.Red G.1 G.2 (.app choiceE e) (family e) := by
  let body := Expr.pi (bel (.bvar 0)) (proofTy (.bvar 1))
  have eq : plug [e] 0 body = family e := by
    simp [body,choiceE,family,bel,belowAt,proofTy,Mc,apps,Primitive.app₂,motive,motB,choice,
      NatBeqSucc.FalseC,NatBeqSucc.TrueC,
      NatAddGo.plugClosed [e] (show motive.lbr = 0 from rfl),N,plug]
  have inst := plugCorrect [e] (by simp [arrayLbr,cl]) body 0 (by change body.lbr ≤ 1; decide)
  rw [eq] at inst
  exact baseFull (.red_beta _ _ _ _ inst
    ⟨by change max choiceE.lbr e.lbr = 0; rw [cl,show choiceE.lbr = 0 from rfl]; rfl,
     by simp [family,bel,belowAt,proofTy,Mc,apps,Primitive.app₂,Expr.lbr,cl,show motive.lbr = 0 from rfl,
       motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC,N]⟩)

private theorem choiceConv {e tail : Expr} (cl : e.lbr = 0) (cTail : tail.lbr = 0)
    (last : Core.DefEq G.1 G.2 (family e) tail true) :
    Core.DefEq G.1 G.2 (.app choiceE e) tail true :=
  baseFull (.defeq_red _ _ _ true true true (choiceBeta cl) (fun _ => last)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by change max choiceE.lbr e.lbr = 0; rw [cl,show choiceE.lbr = 0 from rfl]; rfl,cTail,.inr rfl⟩)

private theorem lbrProof {e : Expr} (cl : e.lbr = 0) : (proofTy e).lbr = 0 := by
  simp [proofTy,Mc,apps,Primitive.app₂,Expr.lbr,cl,motB,choice,NatBeqSucc.FalseC,NatBeqSucc.TrueC]

theorem baseConv (s : Reads G) :
    Core.DefEq G.1 G.2 (.pi Un (.pi (bel Z) TrueC)) (.pi Un (.app choiceE Z)) true := by
  have pp := piDefEq (Γ := G) (d := 3) (A := bel Z) (S := proofTy Z) (T := TrueC) (mode := true)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm (NatBeqSucc.trueConv s.beq) (by decide) rfl)
  exact piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm (choiceConv (e := Z) rfl rfl pp) (by decide) rfl)

theorem succConv (s : Reads G) :
    Core.DefEq G.1 G.2 (.pi N (.pi (bel (.app S (.bvar 0))) (.app motive (.bvar 1))))
      (.pi N (.app choiceE (.app S (.bvar 0)))) true := by
  have step : Core.DefEq G.1 G.2 (.app motive (x 2)) (proofTy (sx 2)) true :=
    baseFull (.defeq_red _ _ _ true true true (redMotive (e := x 2) rfl) (fun _ => NatBeqSucc.mcSucc s.beq)
      (fun h => nomatch h) (fun h => nomatch h) ⟨by decide,by decide,.inr rfl⟩)
  have pp := piDefEq (Γ := G) (d := 3) (A := bel (sx 2)) (S := proofTy (sx 2)) (T := .app motive (x 2)) (mode := true)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm step (by decide) (by decide))
  exact piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatDivLtSucc.symm (choiceConv (e := sx 2) rfl rfl pp) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
theorem helperChecked (s : Reads G) {m : Nat} (mt : G.1.constType m 0 NatPropMatch.matchType 0) :
    Core.Check G.1 G.2 (helperValue m) helperType := by
  let ea := Expr.pi Un (.app choiceE Z)
  let es := Expr.pi N (.app choiceE (.app S (.bvar 0)))
  have a := appCheck (Γ := G) (A := NatPropMatch.mTy)
    (B := .pi N (.pi NatPropMatch.h1T (.pi NatPropMatch.h2T (.app (.bvar 3) (.bvar 2)))))
    (fixedConst mt rfl rfl rfl) (choiceTy s) rfl (by decide)
    ⟨by change max 0 choiceE.lbr = 0; decide,rfl⟩
  have b := appCheck (Γ := G) (A := N) (B := .pi ea (.pi es (.app choiceE (.bvar 2))))
    a (xTy 0) rfl (by decide)
    ⟨by change max (max 0 choiceE.lbr) 0 = 0; decide,rfl⟩
  have c := appCheckC (Γ := G) (A := ea) (A' := .pi Un (.pi (bel Z) TrueC))
    (B := .pi es (.app choiceE (x 0))) b (baseChecked s) (fun _ => baseConv s) rfl (by decide)
    ⟨by change max (max (max 0 choiceE.lbr) 0) zeroBody.lbr = 0; decide,rfl⟩
  have d := appCheckC (Γ := G) (A := es) (A' := .pi N (.pi (bel (.app S (.bvar 0))) (.app motive (.bvar 1))))
    (B := .app choiceE (x 0)) c (succChecked s) (fun _ => succConv s) rfl (by decide)
    ⟨by change max (max (max (max 0 choiceE.lbr) 0) zeroBody.lbr) succBody.lbr = 0; decide,rfl⟩
  let n := x 0
  let h := Expr.fvar 1 (bel n)
  have hc : Core.Check G.1 G.2 h (bel n) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 (apps (.const m []) [choiceE,n,zeroBody,succBody,h]) (proofTy n) := by
    refine baseFull (.check_app _ _ _ (bel n) (proofTy n) (bel n) _ d (.inr (choiceBeta rfl))
      hc (fun h => (h rfl).elim) ?_ ?_)
    · exact plugCorrect [h] rfl _ 0 (by decide)
    · exact ⟨by change max (max (max (max (max 0 choiceE.lbr) 0) zeroBody.lbr) succBody.lbr) 0 = 0; decide,rfl⟩
  have inner := lamCheck (Γ := G) (d := 1) (D := bel n) (T := proofTy n)
    (b := apps (.const m []) [choiceE,n,zeroBody,succBody,.bvar 0])
    (belowTy s (xTy 0) rfl) body
    (by change max (bel n).fvb ((apps (.const 0 []) [choiceE,n,zeroBody,succBody,.bvar 0]).fvb) ≤ 1; decide)
    ⟨by change (Expr.lam (bel n) (apps (.const 0 []) [choiceE,n,zeroBody,succBody,.bvar 0])).lbr = 0; decide,rfl⟩
    (by dsimp only [n]; agreesAux) (by decide)
  refine lamCheck (Γ := G) (d := 0) (D := N) (T := family n)
    (b := .lam (bel (.bvar 0)) (apps (.const m []) [choiceE,.bvar 1,zeroBody,succBody,.bvar 0]))
    (checkN s.basis.nat) inner ?_ ?_ (by dsimp only [n,family]; agreesAux) (by decide)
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

theorem auxFormed (s : Reads G) : HasSort G auxType .zero :=
  ⟨_,piCheckR (G := G) (A := N) (B := proofTy (.bvar 0)) (checkN s.basis.nat) (tMc s (xTy 0) rfl)
    (.inr (redToProp (e := x 0) rfl)) (.limax_zero_r _) (by decide) (by decide),.inl rfl⟩

private theorem brecStepConv (s : Reads G) :
    Core.DefEq G.1 G.2 helperType (brecStep motive motive) true := by
  have cmp : Core.DefEq G.1 G.2 (family (x 2)) (.pi (bel (x 2)) (.app motive (x 2))) true :=
    piDefEq (Γ := G) (A := bel (x 2)) (d := 3) (S := proofTy (x 2)) (T := .app motive (x 2))
      (by decide) (by decide) (by decide) (by decide) rfl rfl
      (NatDivLtSucc.symm (toPropN s) (by decide) (by decide))
  exact piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl cmp

theorem auxChecked (s : Reads G) {helper : Nat} (hd : G.1.constType helper 0 helperType 0) :
    ∃ T, Core.Check G.1 G.2 (auxValue helper) T ∧ Converts G T auxType := by
  have head : Core.Check G.1 G.2 (.const 14 [.zero]) NatZeroLeReal.brecAtZero :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec NatZeroLeReal.brecLevels ⟨rfl,rfl⟩)
  have a := appCheckC (Γ := G) (A := NatPropMatch.mTy) (A' := motTyAct)
    (B := .pi N (.pi (brecStep (.bvar 2) (.bvar 3)) (.app (.bvar 2) (.bvar 1))))
    head (motiveTyAct s) (fun _ => motConv) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (A := N) (B := .pi (brecStep motive motive) (.app motive (.bvar 1)))
    a (xTy 2) rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheckC (Γ := G) (A := brecStep motive motive) (A' := helperType)
    (B := .app motive (x 2)) b (fixedConst hd rfl rfl rfl) (fun _ => brecStepConv s) rfl (by decide)
    ⟨rfl,rfl⟩
  have l := lamCheck (Γ := G) (d := 2) (D := N) (T := .app motive (x 2))
    (b := apps (.const 14 [.zero]) [motive,.bvar 0,.const helper []])
    (checkN s.basis.nat) c (by change (auxValue 0).fvb ≤ 2; decide)
    ⟨by change (auxValue 0).lbr = 0; decide,rfl⟩ (by agreesAux) (by decide)
  exact ⟨_,l,.inr (piDefEq (Γ := G) (d := 2) (mode := false) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (toPropN s))⟩

theorem auxStep {i helper : Nat} {auth : Point → Prop} (s : Reads G) (hd : G.1.constType helper 0 helperType 0)
    (fresh : Fresh G i) (matched : auth (auxPoint i helper)) :
    PointStep auth G (auxPoint i helper) (publishPoint G (auxPoint i helper)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb auxType ≤ 0; decide⟩
    .zero (auxFormed s) ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  obtain ⟨t,ck,conv⟩ := auxChecked s hd
  exact ⟨⟨by change (auxValue 0).lbr = 0; decide,by change (auxValue 0).fvb = 0; decide,
      by change exprLpb (auxValue 0) ≤ 0; decide⟩,t,ck,conv⟩

end VLean.TermAdmission.NatAuxReal
