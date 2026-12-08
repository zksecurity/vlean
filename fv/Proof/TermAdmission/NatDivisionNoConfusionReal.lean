/- The exported `noConfusion_of_Nat`:
   `fun α f a b h => Eq.rec.{0,1} Nat (f a) (fun x _ => Bool.rec … (Nat.beq (f a) x)) (aux (f a)) (f b)
      (congrArg.{u,1} α Nat a b f h)`. -/
import Proof.TermAdmission.NatDivisionAuxReal
import Proof.TermAdmission.NatDivisionBeqStuck
import Proof.TermAdmission.NatDivisionCongrArg

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatNoConfusionReal
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitnessCases (checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open VLean.TermAdmission.NatWitnessBitwise (lamBind)
open NatDivCongr (eqE)
open NatBeqStuck (alpha fv av bv fa fb)
open NatBeqSucc (Mc motB)
open VLean.Core.Families.Example.Equality.Relocated (recursorType)

def u : Level := .param 0
def hv : Expr := .fvar 4 (eqE u alpha av bv)
def eqRefl : Expr := apps (.const 171 [L]) [N,fa]
def motiveNC : Expr := .lam N (.lam (eqE L N fa (.bvar 0)) (Mc fa (.bvar 1)))
def auxApp (ia : Nat) : Expr := .app (.const ia []) fa
def cgApp (icg : Nat) : Expr := apps (.const icg [u,L]) [alpha,N,av,bv,fv,hv]
def noBody (ia icg : Nat) : Expr := apps (.const 172 [.zero,L]) [N,fa,motiveNC,auxApp ia,fb,cgApp icg]
def noType : Expr := close true [hv,bv,av,fv,alpha] (Mc fa fb)
def noValue (ia icg : Nat) : Expr := close false [hv,bv,av,fv,alpha] (noBody ia icg)
def noPoint (i ia icg : Nat) : Point := ⟨i,NatDivNoConfusion.key,1,noType,.theoremDecl (noValue ia icg)⟩

theorem typeExact : noType = NatDivNoConfusion.declType := by
  unfold noType NatDivNoConfusion.declType
  rfl

/-! ## Levels -/

local macro "ncLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param)

private def rA : Expr := .fvar 0 (.sort L)
private def ra : Expr := .fvar 1 rA
private def rb : Expr := .fvar 4 rA
private def rMotiveType : Expr := close true [rb] (.pi (eqE L rA ra rb) (.sort .zero))
private def rMotive : Expr := .fvar 2 rMotiveType
private def rMinor : Expr := .fvar 3 (apps rMotive [ra,apps (.const 171 [L]) [rA,ra]])
private def rMajor : Expr := .fvar 5 (eqE L rA ra rb)
/-- `Eq.rec` at the levels `[0,1]`. -/
def recAtL : Expr := close true [rMajor,rb,rMinor,rMotive,ra,rA] (apps rMotive [rb,rMajor])

theorem recLevelsL : LInstS recursorType [.zero,L] recAtL := by
  unfold recursorType recAtL rMajor rb rMinor rMotive rMotiveType ra rA
  simp only [VLean.Core.Families.Example.Equality.Relocated.major,VLean.Core.Families.Example.Equality.Relocated.b,
    VLean.Core.Families.Example.Equality.Relocated.minor,VLean.Core.Families.Example.Equality.Relocated.motive,
    VLean.Core.Families.Example.Equality.Relocated.motiveType,VLean.Core.Families.Example.Equality.Relocated.a,
    VLean.Core.Families.Example.Equality.Relocated.A,VLean.Core.Families.Example.Equality.Relocated.target,
    VLean.Core.Families.Example.Equality.Relocated.refl,VLean.Core.Families.Example.Equality.Relocated.paramType,
    VLean.Core.Families.Example.Equality.Relocated.familyHead,VLean.Core.Families.Example.Equality.Relocated.reflHead,
    VLean.Core.Families.Example.Equality.Relocated.u,VLean.Core.Families.Example.Equality.Relocated.v,
    VLean.Core.Families.Example.Equality.Relocated.prop,VLean.Core.Families.Example.Equality.Relocated.minorType,eqE]
  ncLevels

private def cB : Expr := .fvar 1 (.sort L)
private def ca1 : Expr := .fvar 2 alpha
private def ca2 : Expr := .fvar 3 alpha
private def cf : Expr := .fvar 4 (.pi alpha cB)
private def ch : Expr := .fvar 5 (eqE u alpha ca1 ca2)
private def cgoal (x : Expr) : Expr := eqE L cB (.app cf ca1) (.app cf x)
/-- `congrArg` at the levels `[u,1]`. -/
def congrAtL : Expr := close true [ch,cf,ca2,ca1,cB,alpha] (cgoal ca2)

theorem congrLevels : LInstS NatDivCongr.congrType [u,L] congrAtL := by
  simp only [NatDivCongr.congrType,congrAtL,ch,cf,ca2,ca1,cB,cgoal,NatDivCongr.hv,NatDivCongr.fv,NatDivCongr.a2,
    NatDivCongr.a1,NatDivCongr.B,NatDivCongr.A,NatDivCongr.goal,NatDivCongr.eqE,alpha,u,NatDivCongr.p0,NatDivCongr.p1]
  ncLevels

/-! ## Typing -/

structure Reads (G : Context) : Prop where
  aux : NatAuxReal.Reads G
  cg : NatDivCongr.Reads G

variable {G : Context}

private theorem tAlpha : Core.Check G.1 G.2 alpha (.sort u) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tFv : Core.Check G.1 G.2 fv (.pi alpha N) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tAv : Core.Check G.1 G.2 av alpha := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tBv : Core.Check G.1 G.2 bv alpha := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tHv : Core.Check G.1 G.2 hv (eqE u alpha av bv) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem tN (s : Reads G) : Core.Check G.1 G.2 N (.sort L) := checkN s.aux.beq.recf.nat

theorem tFa (xv : Expr) (cx : Core.Check G.1 G.2 xv alpha) (lx : xv.lbr = 0) :
    Core.Check G.1 G.2 (.app fv xv) N :=
  appCheck (Γ := G) (A := alpha) (B := N) tFv cx lx (by decide) ⟨by simp [Expr.lbr,fv,alpha,lx],by simp [Example.plug,Expr.lbr,N,Core.Families.Example.Natural.N]⟩

theorem tMcAB (s : NatAuxReal.Reads G) {a b : Expr} (ha : Core.Check G.1 G.2 a N) (hb : Core.Check G.1 G.2 b N)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.Check G.1 G.2 (Mc a b) (.app motB (Primitive.app₂ 26 a b)) := by
  have hc : Core.Check G.1 G.2 (.const 18 [L]) NatAuxReal.recTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.beq.bool.recursor NatAuxReal.recLevels ⟨rfl,rfl⟩)
  have g := appCheck (Γ := G) (B := .pi (.app (.bvar 0) BoolWitness.left) (.pi (.app (.bvar 1) BoolWitness.right)
    (.pi BoolWitness.choice (.app (.bvar 3) (.bvar 0))))) hc (NatAuxReal.motBTy s) rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheckC (Γ := G) (B := .pi (.app motB BoolWitness.right) (.pi BoolWitness.choice (.app motB (.bvar 0))))
    g (fixedConst s.falseTy rfl rfl rfl) (fun _ => NatAuxReal.betaMotive 16) rfl (by decide) ⟨rfl,rfl⟩
  have rr := appCheckC (Γ := G) (B := .pi BoolWitness.choice (.app motB (.bvar 0))) h
    (fixedConst s.trueTy rfl rfl rfl) (fun _ => NatAuxReal.betaMotive 17) rfl (by decide) ⟨rfl,rfl⟩
  have t := NatAuxReal.tBeq s ha hb la lb
  have l : (Primitive.app₂ 26 a b).lbr = 0 := by simp [Primitive.app₂,Expr.lbr,la,lb]
  exact appCheck (Γ := G) (B := .app motB (.bvar 0)) rr t l (by decide)
    ⟨by simp [Expr.lbr,l,NatBeqSucc.FalseC,NatBeqSucc.TrueC,motB,BoolWitness.choice],by simp [Example.plug,Expr.lbr,l,motB,BoolWitness.choice]⟩

def x5 : Expr := .fvar 5 N
def h6 : Expr := .fvar 6 (eqE L N fa x5)

local macro "agreesNC" : tactic => `(tactic|
  simp [x5,h6,motiveNC,cgApp,auxApp,eqRefl,noBody,Example.agrees,Example.bind,Example.plug,close,fa,fb,fv,av,bv,hv,alpha,u,eqE,NatDivCongr.eqE,Mc,motB,apps,
    Primitive.app₂,N,Core.Families.Example.Natural.N,NatBeqSucc.FalseC,NatBeqSucc.TrueC,BoolWitness.choice,
    Expr.lbr,Expr.fvb,plug])


def motAct : Expr := .pi N (.pi (eqE L N fa (.bvar 0)) (.app motB (Primitive.app₂ 26 fa (.bvar 1))))
def motExp : Expr := .pi N (.pi (eqE L N fa (.bvar 0)) (.sort .zero))

theorem tMotive (s : Reads G) : Core.Check G.1 G.2 motiveNC motAct := by
  have x5c : Core.Check G.1 G.2 x5 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have dom := NatDivCongr.tEq s.cg L (tN s) (tFa av tAv (by decide)) x5c (by decide) (by decide) rfl
  have body := tMcAB s.aux (tFa av tAv (by decide)) x5c (by decide) rfl
  have inner := lamBind (G := G) (d := 6) dom body (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl
  exact lamBind (G := G) (d := 5) (tN s) inner (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl

theorem redMotBBeq (m : Expr) (lm : m.lbr = 0) : Core.Red G.1 G.2 (.app motB m) (.sort .zero) :=
  Recursive.beta (s := G.1) (ds := G.2) lm (a := BoolWitness.choice) (b := .sort .zero) (by decide)
    ⟨by simp [Expr.lbr,motB,BoolWitness.choice,lm],by simp [Recursive.openOne,Expr.lbr]⟩

theorem bodyConv (m : Expr) (lm : m.lbr = 0) :
    Core.DefEq G.1 G.2 (.app motB m) (.sort .zero) true :=
  baseFull (.defeq_red _ _ _ true true false (redMotBBeq m lm) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [Expr.lbr,motB,BoolWitness.choice,lm],rfl,.inr rfl⟩)

theorem motConv : Core.DefEq G.1 G.2 motAct motExp true :=
  piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (bodyConv (Primitive.app₂ 26 fa x5) (by decide)))

local macro "lbrC" : tactic => `(tactic|
  first | decide | rfl | exact Nat.le_of_ble_eq_true rfl)

theorem normalFaFa (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc fa fa) 2 :=
  NatBeqStuck.normalMc_a s.aux.beq

theorem normalFaFb (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc fa fb) 2 :=
  NatBeqStuck.normalMc_b s.aux.beq

/-- A beta redex over the motive reduces to its normal `Bool.rec` body. -/
theorem convTo (s : Reads G) {e r : Expr} (red : Core.Red G.1 G.2 e r) (nr : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) r 2)
    (le : e.lbr = 0) (lr : r.lbr = 0) (hpc : primitiveClass G.1 r = 0) :
    Core.DefEq G.1 G.2 e r true :=
  baseFull (.defeq_red_ev _ _ _ r r N N N .zero true true false false red (fun h => nomatch h) (fun _ => rfl)
    (fun h => nomatch h) (fun h => (h ⟨rfl,rfl⟩).elim) (.inl rfl) (.inr ⟨rfl,fun h => h.2.2.1 hpc⟩)
    (fun _ => nr) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (fun h => nomatch h) (fun h => nomatch h) ⟨le,lr,.inr rfl⟩)

set_option maxHeartbeats 8000000 in
theorem noChecked (s : Reads G) (hd : G.1.constType 955 0 NatAuxReal.auxType 0)
    (hc : G.1.constType 954 2 NatDivCongr.congrType 0) :
    ∃ T, Core.Check G.1 G.2 (noValue 955 954) T ∧ Converts G T noType := by
  have lfa : fa.lbr = 0 := by decide
  have lfb : fb.lbr = 0 := by decide
  have faC := tFa (G := G) av tAv (by decide)
  have fbC := tFa (G := G) bv tBv (by decide)
  have c0 : Core.Check G.1 G.2 (.const 172 [.zero,L]) recAtL :=
    baseFull (.check_const 172 2 0 [.zero,L] _ _ rfl s.cg.eqRec recLevelsL ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort L) c0 (tN s) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := N) c1 faC lfa (by decide) ⟨by decide,by decide⟩
  have c3 := appCheckC (Γ := G) (A' := motAct) c2 (tMotive s) (fun _ => motConv) (by decide) (by decide)
    ⟨by decide,by decide⟩
  have auxT : Core.Check G.1 G.2 (auxApp 955) (Mc fa fa) :=
    appCheck (Γ := G) (A := N) (B := NatAuxReal.proofTy (.bvar 0)) (fixedConst hd rfl rfl rfl) faC lfa (by decide)
      ⟨by simp [auxApp,Expr.lbr,lfa],by decide⟩
  have redRefl : Core.Red G.1 G.2 (.app (.app motiveNC fa) eqRefl) (Mc fa fa) :=
    Recursive.betaChainRow (k := 1) rfl (by decide)
  have minorConv : Core.DefEq G.1 G.2 (Mc fa fa) (.app (.app motiveNC fa) eqRefl) true :=
    NatDivLtSucc.symm (convTo s redRefl (normalFaFa s) (by decide) (by decide) rfl) (by decide) (by decide)
  have c4 := appCheckC (Γ := G) (A' := Mc fa fa) c3 auxT (fun _ => minorConv) (by simp [auxApp,Expr.lbr,lfa]) (by decide)
    ⟨by decide,by decide⟩
  have c5 := appCheck (Γ := G) (A := N) c4 fbC lfb (by decide) ⟨by decide,by decide⟩
  have g0 : Core.Check G.1 G.2 (.const 954 [u,L]) congrAtL :=
    baseFull (.check_const 954 2 0 [u,L] _ _ rfl hc congrLevels ⟨rfl,rfl⟩)
  have g1 := appCheck (Γ := G) (A := .sort u) g0 (tAlpha (G := G)) (by decide) (by decide) ⟨by decide,by decide⟩
  have g2 := appCheck (Γ := G) (A := .sort L) g1 (tN s) (by decide) (by decide) ⟨by decide,by decide⟩
  have g3 := appCheck (Γ := G) (A := alpha) g2 (tAv (G := G)) (by decide) (by decide) ⟨by decide,by decide⟩
  have g4 := appCheck (Γ := G) (A := alpha) g3 (tBv (G := G)) (by decide) (by decide) ⟨by decide,by decide⟩
  have g5 := appCheck (Γ := G) (A := .pi alpha N) g4 (tFv (G := G)) (by decide) (by decide) ⟨by decide,by decide⟩
  have g6 := appCheck (Γ := G) (A := eqE u alpha av bv) g5 (tHv (G := G)) (by decide) (by decide) ⟨by decide,by decide⟩
  have cgT : Core.Check G.1 G.2 (cgApp 954) (eqE L N fa fb) := g6
  have c6 := appCheck (Γ := G) c5 cgT (by decide) (by decide) ⟨by decide,by decide⟩
  have bodyT : Core.Check G.1 G.2 (noBody 955 954) (.app (.app motiveNC fb) (cgApp 954)) := c6
  have dom4 := NatDivCongr.tEq s.cg u (tAlpha (G := G)) (tAv (G := G)) (tBv (G := G)) rfl rfl rfl
  have fT : Core.Check G.1 G.2 (.pi alpha N) (.sort (.max u L)) :=
    piCheck (Γ := G) (A := alpha) (B := N) (tAlpha (G := G)) (tN s) (w := .max u L)
      (.limax_pos _ _ _ (by decide) (by unfold u L; familyMaxFact)) rfl
  have v4 := lamBind (G := G) (d := 4) dom4 bodyT (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl
  have v3 := lamBind (G := G) (d := 3) (tAlpha (G := G)) v4 (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl
  have v2 := lamBind (G := G) (d := 2) (tAlpha (G := G)) v3 (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl
  have v1 := lamBind (G := G) (d := 1) fT v2 (by decide) ⟨by decide,by decide⟩ (by agreesNC) (by decide) rfl
  have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
    (by agreesNC) (by decide) rfl
  have red : Core.Red G.1 G.2 (.app (.app motiveNC fb) (cgApp 954)) (Mc fa fb) :=
    Recursive.betaChainRow (k := 1) rfl (by decide)
  have fin : Core.DefEq G.1 G.2 (.app (.app motiveNC fb) (cgApp 954)) (Mc fa fb) true :=
    convTo s red (normalFaFb s) (by decide) (by decide) rfl
  exact ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl fin)))))⟩

open NatAddWitness.PUnitBlock (piAt)

theorem noFormed (s : Reads G) : HasSort G noType .zero := by
  have faC := tFa (G := G) av tAv (by decide)
  have fbC := tFa (G := G) bv tBv (by decide)
  have dom4 := NatDivCongr.tEq s.cg u (tAlpha (G := G)) (tAv (G := G)) (tBv (G := G)) rfl rfl rfl
  have body := tMcAB s.aux faC fbC (by decide) (by decide)
  have fT : Core.Check G.1 G.2 (.pi alpha N) (.sort (.max u L)) :=
    piCheck (Γ := G) (A := alpha) (B := N) (tAlpha (G := G)) (tN s) (w := .max u L)
      (.limax_pos _ _ _ (by decide) (by unfold u L; familyMaxFact)) rfl
  have p4 := NatAuxReal.piCheckR (G := G) (A := eqE u alpha av bv) (B := Example.bind 4 0 (Mc fa fb)) dom4
    body (.inr (redMotBBeq (Primitive.app₂ 26 fa fb) (by decide))) (.limax_zero_r _) (by decide) (by decide)
  have p3 := piAt (Γ := G) (d := 3) (A := alpha) (tAlpha (G := G)) p4 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := alpha) (tAlpha (G := G)) p3 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := .pi alpha N) fT p2 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (A := .sort u) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_zero_r _)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem noClosedType : Closed 1 noType := ⟨rfl,rfl,by decide⟩
theorem noClosedValue : Closed 1 (noValue 955 954) := ⟨rfl,rfl,by decide⟩

/-- `noConfusion_of_Nat` at slot `i`, over `aux` at 955 and `congrArg` at 954. -/
theorem noStep {i : Nat} {auth : Point → Prop} (s : Reads G) (hd : G.1.constType 955 0 NatAuxReal.auxType 0)
    (hc : G.1.constType 954 2 NatDivCongr.congrType 0) (fresh : Fresh G i) (matched : auth (noPoint i 955 954)) :
    PointStep auth G (noPoint i 955 954) (publishPoint G (noPoint i 955 954)) := by
  obtain ⟨T,ck,conv⟩ := noChecked s hd hc
  refine .admit fresh matched noClosedType .zero (noFormed s) ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨noClosedValue,T,ck,conv⟩

theorem noAfter (G : Context) (i : Nat) :
    (publishPoint G (noPoint i 955 954)).1.constType i 1 noType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatNoConfusionReal
