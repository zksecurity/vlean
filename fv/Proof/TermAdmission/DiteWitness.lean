/- `dite` at slot 166: `Bool.casesOn` on `Decidable.decide c h` with the proof `reflects_decide c h`
selecting the branch. The slots of `Bool.casesOn`, `Not` and `Decidable.reflects_decide`, and the two
unfoldings of `Bool.Reflects` at the constructors, are read from the history. -/
import Proof.TermAdmission.DecidableWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.DiteWitness
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck appInfer piCheck bind agrees)
open EqualityElimination (lamCheck)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatLeFamily (constAt fvarChecked sortChecked)

private abbrev u : Level := .param 0
private abbrev one : Level := .succ .zero
private def Pr : Expr := .sort .zero
private def Bl : Expr := .const 15 []
private def falseC : Expr := .const 16 []
private def trueC : Expr := .const 17 []
private def D : Expr := .const 162 []
private def Refl (b p : Expr) : Expr := .app (.app (.const 159 []) b) p
private def NotE (nt : Nat) (p : Expr) : Expr := .app (.const nt []) p
private def decideC : Expr := .const 165 []

/-- `Bool.casesOn.{u}` as exported. -/
def casesTypeB : Expr :=
  .pi (.pi Bl (.sort u)) (.pi Bl (.pi (.app (.bvar 1) falseC) (.pi (.app (.bvar 2) trueC) (.app (.bvar 3) (.bvar 2)))))

/-- `Decidable.reflects_decide`'s type. -/
def reflectsType : Expr :=
  .pi Pr (.pi (.app D (.bvar 0)) (Refl (.app (.app decideC (.bvar 1)) (.bvar 0)) (.bvar 1)))

def diteType (nt : Nat) : Expr :=
  .pi (.sort u) (.pi Pr (.pi (.app D (.bvar 0)) (.pi (.pi (.bvar 1) (.bvar 3)) (.pi (.pi (NotE nt (.bvar 2)) (.bvar 4)) (.bvar 4)))))

def diteValue (bc nt rd : Nat) : Expr :=
  .lam (.sort u) (.lam Pr (.lam (.app D (.bvar 0)) (.lam (.pi (.bvar 1) (.bvar 3)) (.lam (.pi (NotE nt (.bvar 2)) (.bvar 4))
    (.app (.app (.app (.app (.app (.const bc [u]) (.lam Bl (.pi (Refl (.bvar 0) (.bvar 4)) (.bvar 6))))
      (.app (.app decideC (.bvar 3)) (.bvar 2))) (.bvar 0)) (.bvar 1))
      (.app (.app (.const rd []) (.bvar 3)) (.bvar 2)))))))

def ditePoint (bc nt rd : Nat) : Point := ⟨166,.str .anonymous "dite",1,diteType nt,.definition (diteValue bc nt rd)⟩

/-- What `dite` reads from the history. -/
structure Needs (bc nt rd : Nat) (G : Context) : Prop where
  bool : G.1.constType 15 0 (.sort one) 0
  falseTy : G.1.constType 16 0 Bl 0
  trueTy : G.1.constType 17 0 Bl 0
  refl : G.1.constType 159 0 (.pi Bl (.pi Pr Pr)) 0
  decF : G.1.constType 162 0 DecidableClass.formerType 0
  decide : G.1.constType 165 0 DecidableClass.projType 0
  cases : G.1.constType bc 1 casesTypeB 0
  not : G.1.constType nt 0 (.pi Pr Pr) 0
  reflects : G.1.constType rd 0 reflectsType 0
  unfoldFalse : ∀ x : Expr, x.lbr = 0 → Core.DefEq G.1 G.2 (NotE nt x) (Refl falseC x) true
  unfoldTrue : ∀ x : Expr, x.lbr = 0 → Core.DefEq G.1 G.2 x (Refl trueC x) true


section Checking
variable {bc nt rd : Nat} {G : Context}
open NatAddWitness.PProdBlock (piAt)

private def al : Expr := .fvar 0 (.sort u)
private def cc : Expr := .fvar 1 Pr
private def hd : Expr := .fvar 2 (.app D cc)
private def tt : Expr := .fvar 3 (.pi cc al)
private def ee (nt : Nat) : Expr := .fvar 4 (.pi (NotE nt cc) al)

local macro "diteSide" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,Example.plug,NotE,Refl,al,cc,hd,D,Pr,Bl,decideC,falseC,trueC,Core.Families.Example.Natural.L])

private theorem typeAl : Core.Check G.1 G.2 al (.sort u) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeCc : Core.Check G.1 G.2 cc Pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typeNot (n : Needs bc nt rd G) : Core.Check G.1 G.2 (NotE nt cc) Pr :=
  appCheck (Γ := G) (A := Pr) (B := Pr) (constAt n.not rfl rfl rfl) typeCc rfl (by decide) ⟨rfl,rfl⟩

private theorem typeDc (n : Needs bc nt rd G) : Core.Check G.1 G.2 (.app D cc) (.sort one) :=
  appCheck (Γ := G) (A := Pr) (B := .sort one) (constAt n.decF rfl rfl rfl) typeCc rfl (by decide) ⟨rfl,rfl⟩

private theorem typeDomT : Core.Check G.1 G.2 (.pi cc al) (.sort u) :=
  piAt (Γ := G) (d := 2) (A := cc) (B := al) typeCc typeAl (by familyImaxFact) (by diteSide) (by diteSide)
    (by diteSide) (by diteSide)

private theorem typeDomE (n : Needs bc nt rd G) : Core.Check G.1 G.2 (.pi (NotE nt cc) al) (.sort u) :=
  piAt (Γ := G) (d := 2) (A := NotE nt cc) (B := al) (typeNot n) typeAl (by familyImaxFact) (by diteSide) (by diteSide)
    (by diteSide) (by diteSide)

private theorem formed (n : Needs bc nt rd G) : ∃ w, HasSort G (diteType nt) w := by
  have r5 := piAt (Γ := G) (d := 4) (A := .pi (NotE nt cc) al) (B := al) (typeDomE n) typeAl (by familyImaxFact)
    (by diteSide) (by diteSide) (by diteSide) (by diteSide)
  have r4 := piAt (Γ := G) (d := 3) (A := .pi cc al) (typeDomT) r5 (by familyImaxFact)
    (by diteSide) (by diteSide) (by diteSide) (by diteSide)
  have r3 := piAt (Γ := G) (d := 2) (A := .app D cc) (typeDc n) r4 (by familyImaxFact)
    (by diteSide) (by diteSide) (by diteSide) (by diteSide)
  have r2 := piAt (Γ := G) (d := 1) (A := Pr) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) r3 (by familyImaxFact)
    (by diteSide) (by diteSide) (by diteSide) (by diteSide)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := .sort u) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) r2 (by familyImaxFact)
    (by diteSide) (by diteSide) (by diteSide) (by diteSide),.inl rfl⟩



private def Mot : Expr := .lam Bl (.pi (Refl (.bvar 0) cc) al)

private theorem redMot {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app Mot x) (.pi (Refl x cc) al) :=
  Recursive.beta lx (a := Bl) (b := .pi (Refl (.bvar 0) cc) al) (by decide)
    ⟨by simp [Expr.lbr,Mot,Bl,Refl,cc,al,lx],by simp [Recursive.openOne,Expr.lbr,Refl,cc,al,lx]⟩

private theorem shapePi {a b : Expr} (n : Needs bc nt rd G) : Core.Shape G.1 (.pi a b) :=
  .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial

/-- Two pis with convertible domains over the same closed body convert. -/
private theorem piDomain {a a' : Expr} {d : Nat} (dom : Core.DefEq G.1 G.2 a a' true)
    (fa : (Expr.pi a al).fvb ≤ d) (fa' : (Expr.pi a' al).fvb ≤ d) (la : a.lbr = 0) (la' : a'.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi a al) (.pi a' al) true :=
  baseFull (.defeq_pi a a' al al al al d true true (fun _ => dom) fa fa'
    (.inst_skip _ _ _ rfl (by simp [Expr.lbr,al])) (.inst_skip _ _ _ rfl (by simp [Expr.lbr,al]))
    (fun h => (h rfl).elim) ⟨by simp [Expr.lbr,la,al],by simp [Expr.lbr,la',al],.inr rfl⟩)

private theorem symmDef {a b : Expr} (h : Core.DefEq G.1 G.2 a b true) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.DefEq G.1 G.2 b a true :=
  baseFull (.defeq_symm _ _ true true h ⟨lb,la,.inr rfl⟩)

private theorem convMot (n : Needs bc nt rd G) {x : Expr} (lx : x.lbr = 0) {a : Expr} (la : a.lbr = 0)
    (dom : Core.DefEq G.1 G.2 a (Refl x cc) true) (fa : (Expr.pi a al).fvb ≤ 5)
    (fa' : (Expr.pi (Refl x cc) al).fvb ≤ 5) :
    Core.DefEq G.1 G.2 (.pi a al) (.app Mot x) true := by
  have lr : (Refl x cc).lbr = 0 := by simp [Refl,Expr.lbr,lx,cc]
  have tail := piDomain (d := 5) (symmDef dom la lr) fa' fa lr la
  have fwd : Core.DefEq G.1 G.2 (.app Mot x) (.pi a al) true :=
    baseFull (.defeq_red _ _ _ true true true (redMot lx) (fun _ => tail) (fun h => nomatch h) (fun h => nomatch h)
      ⟨by simp [Expr.lbr,Mot,Bl,Refl,cc,al,lx],by simp [Expr.lbr,la,al],.inr rfl⟩)
  exact symmDef fwd (by simp [Expr.lbr,Mot,Bl,Refl,cc,al,lx]) (by simp [Expr.lbr,la,al])


private theorem typeRefl (n : Needs bc nt rd G) {x : Expr} (cx : Core.Check G.1 G.2 x Bl) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (Refl x cc) Pr := by
  have h1 := appCheck (Γ := G) (A := Bl) (B := .pi Pr Pr) (constAt n.refl rfl rfl rfl) cx lx (by decide)
    ⟨by simp [Expr.lbr,lx],rfl⟩
  exact appCheck (Γ := G) (A := Pr) (B := Pr) h1 typeCc rfl (by decide) ⟨by simp [Expr.lbr,lx,cc],rfl⟩

private theorem casesLevels : LInstS casesTypeB [u] casesTypeB := by
  unfold casesTypeB
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

local macro "diteLam" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,al,cc,hd,tt,ee,Mot,NotE,Refl,D,Pr,Bl,decideC,falseC,trueC,Expr.lbr])

private theorem checkedBody (n : Needs bc nt rd G) : Core.Check G.1 G.2 (diteValue bc nt rd) (diteType nt) := by
  have hM : Core.Check G.1 G.2 Mot (.pi Bl (.sort u)) := by
    open EqualityElimination in
    exact lamCheck (Γ := G) (D := Bl) (b := .pi (Refl (.bvar 0) cc) al) (T := .sort u) (d := 5) (l := one)
      (constAt n.bool rfl rfl rfl)
      (piAt (Γ := G) (d := 6) (A := Refl (.fvar 5 Bl) cc) (B := al)
        (typeRefl n (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl) typeAl (by familyImaxFact) (by diteSide) (by diteSide)
        (by diteSide) (by diteSide))
      (by decide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide)
  have K : Core.Check G.1 G.2 (.const bc [u]) casesTypeB :=
    baseFull (.check_const _ _ 0 _ _ _ rfl n.cases casesLevels ⟨rfl,rfl⟩)
  have g1 := appCheck (Γ := G) (A := .pi Bl (.sort u))
    (B := .pi Bl (.pi (.app (.bvar 1) falseC) (.pi (.app (.bvar 2) trueC) (.app (.bvar 3) (.bvar 2))))) K hM rfl
    (by simp [Expr.lbr,Bl,falseC,trueC]) ⟨rfl,rfl⟩
  have chd : Core.Check G.1 G.2 hd (.app D cc) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have d1 := appCheck (Γ := G) (A := Pr) (B := .pi (.app D (.bvar 0)) Bl) (constAt n.decide rfl rfl rfl) typeCc rfl
    (by decide) ⟨rfl,rfl⟩
  have dd : Core.Check G.1 G.2 (.app (.app decideC cc) hd) Bl :=
    appCheck (Γ := G) (A := .app D cc) (B := Bl) d1 chd rfl (by decide) ⟨rfl,rfl⟩
  have g2 := appCheck (Γ := G) (A := Bl)
    (B := .pi (.app Mot falseC) (.pi (.app Mot trueC) (.app Mot (.bvar 2)))) g1 dd rfl
    (by simp [Expr.lbr,Mot,Bl,Refl,cc,al,falseC,trueC]) ⟨rfl,rfl⟩
  have ce : Core.Check G.1 G.2 (ee nt) (.pi (NotE nt cc) al) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ct : Core.Check G.1 G.2 tt (.pi cc al) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have g3 := appCheckC (Γ := G) (A := .app Mot falseC) (A' := .pi (NotE nt cc) al)
    (B := .pi (.app Mot trueC) (.app Mot (.app (.app decideC cc) hd))) g2 ce
    (fun _ => convMot n (x := falseC) rfl (a := NotE nt cc) (by simp [Expr.lbr,NotE,cc])
      (n.unfoldFalse cc rfl) (by simp [Expr.fvb,NotE,cc,al,Refl,falseC]) (by simp [Expr.fvb,NotE,cc,al,Refl,falseC]))
    rfl (by simp [Expr.lbr,Mot,Bl,Refl,cc,al,falseC,trueC,decideC,hd,D]) ⟨rfl,rfl⟩
  have g4 := appCheckC (Γ := G) (A := .app Mot trueC) (A' := .pi cc al)
    (B := .app Mot (.app (.app decideC cc) hd)) g3 ct
    (fun _ => convMot n (x := trueC) rfl (a := cc) rfl
      (n.unfoldTrue cc rfl) (by simp [Expr.fvb,cc,al,Refl,trueC]) (by simp [Expr.fvb,cc,al,Refl,trueC]))
    rfl (by simp [Expr.lbr,Mot,Bl,Refl,cc,al,trueC,decideC,hd,D]) ⟨rfl,rfl⟩
  have e4 : Example.plug [tt] 0 (Mot.app ((decideC.app cc).app hd)) = Mot.app ((decideC.app cc).app hd) := by
    simp [Example.plug,Mot,Bl,Refl,cc,al,decideC,hd,D,Expr.lbr]
  rw [e4] at g4
  have r1 := appCheck (Γ := G) (A := Pr)
    (B := .pi (.app D (.bvar 0)) (Refl (.app (.app decideC (.bvar 1)) (.bvar 0)) (.bvar 1)))
    (constAt n.reflects rfl rfl rfl) typeCc rfl (by decide) ⟨rfl,rfl⟩
  have rd1 : Core.Check G.1 G.2 (.app (.app (.const rd []) cc) hd) (Refl (.app (.app decideC cc) hd) cc) :=
    appCheck (Γ := G) (A := .app D cc) (B := Refl (.app (.app decideC cc) (.bvar 0)) cc) r1 chd rfl
      (by simp [Expr.lbr,Refl,decideC,cc]) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2
      (.app (.app (.app (.app (.app (.const bc [u]) Mot) (.app (.app decideC cc) hd)) (ee nt)) tt)
        (.app (.app (.const rd []) cc) hd)) al :=
    baseFull (.check_app _ _ _ _ _ _ _ g4 (.inr (Recursive.betaStepRow rfl ⟨by decide,by decide⟩)) rd1
      (fun ne => (ne rfl).elim) (.inst_skip al [(.app (.app (.const rd []) cc) hd)] 0 (by simp [arrayLbr,Expr.lbr,cc,hd,D]) (by simp [Expr.lbr,al]))
      ⟨by simp [Expr.lbr,Mot,Bl,Refl,cc,al,decideC,hd,D,tt,ee,NotE],by simp [Expr.lbr,al]⟩)
  have top : Core.Check G.1 G.2 (diteValue bc nt rd) _ :=
    lamCheck (Γ := G) (D := .sort u) (b := _) (T := _) (d := 0) (l := .succ u) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (lamCheck (Γ := G) (D := Pr) (b := _) (T := _) (d := 1) (l := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
        (lamCheck (Γ := G) (D := .app D cc) (b := _) (T := _) (d := 2) (l := one) (typeDc n)
          (lamCheck (Γ := G) (D := .pi cc al) (b := _) (T := _) (d := 3) (l := u) typeDomT
            (lamCheck (Γ := G) (D := .pi (NotE nt cc) al) (b := _) (T := _) (d := 4) (l := u) (typeDomE n)
              body (by diteSide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide))
            (by diteSide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide))
          (by diteSide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide))
        (by diteSide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide))
      (by diteSide) ⟨rfl,rfl⟩ (by diteLam) (by diteSide)
  exact top


theorem step {auth : Point → Prop} (n : Needs bc nt rd G) (fresh : Fresh G 166)
    (matched : auth (ditePoint bc nt rd)) :
    PointStep auth G (ditePoint bc nt rd) (publishPoint G (ditePoint bc nt rd)) := by
  obtain ⟨w,formed⟩ := formed n
  refine .admit fresh matched ?_ w formed ?_ (fun _ h => nomatch h)
  · exact ⟨rfl,rfl,by simp [ditePoint,diteType,Expr.lbr,Expr.fvb,exprLpb,lpb,NotE,Refl,Pr,Bl,D,decideC]⟩
  · intro body h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by simp [ditePoint,diteValue,Expr.lbr,Expr.fvb,exprLpb,lpb,NotE,Refl,Pr,Bl,D,decideC]⟩,
      diteType nt,checkedBody n,.inl rfl⟩

end Checking

end VLean.TermAdmission.DiteWitness
