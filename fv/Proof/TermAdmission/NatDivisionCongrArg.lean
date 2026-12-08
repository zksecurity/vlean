/- The exported `congrArg`: `Eq.rec.{0,u} α a₁ (fun x _ => f a₁ = f x) (rfl (f a₁)) a₂ h`. It reads the
   three `Eq` slots (170, 171, 172) and the exported `rfl` at any slot. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatWitnessEq

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDivCongr
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (piCheck appCheck plug plugCorrect close)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open VLean.Core.Families.Example.Equality.Relocated (recursorType)

private theorem lamBind {G : Context} {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : Example.agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  EqualityElimination.lamCheck (b := Example.bind d 0 e) dom
    (by rw [opened]; exact val) fresh closed scope small

theorem lbr_plug {xs : List Expr} (hxs : ∀ x ∈ xs, x.lbr = 0) :
    ∀ (e : Expr) (k : Nat), e.lbr ≤ k + xs.length → (Example.plug xs k e).lbr ≤ k := by
  intro e
  induction e with
  | bvar i =>
    intro k h
    simp only [Expr.lbr] at h
    by_cases hi : i < k
    · simp [Example.plug,hi,Expr.lbr]; omega
    · have hlen : i - k < xs.length := by omega
      have hm : xs.getD (i-k) (.bvar i) ∈ xs := by
        have : xs.getD (i-k) (.bvar i) = xs[i-k] := by simp [List.getD_eq_getElem?_getD,hlen]
        rw [this]; exact List.getElem_mem _
      simp only [Example.plug,hi,ite_false]
      rw [hxs _ hm]; omega
  | app f x ihf ihx =>
    intro k h
    simp only [Example.plug,Expr.lbr,Nat.max_le] at h ⊢
    exact ⟨ihf k h.1,ihx k h.2⟩
  | lam a b iha ihb =>
    intro k h
    simp only [Example.plug,Expr.lbr,Nat.max_le] at h ⊢
    have := ihb (k+1) (by omega)
    exact ⟨iha k h.1,by omega⟩
  | pi a b iha ihb =>
    intro k h
    simp only [Example.plug,Expr.lbr,Nat.max_le] at h ⊢
    have := ihb (k+1) (by omega)
    exact ⟨iha k h.1,by omega⟩
  | letE t v b iht ihv ihb =>
    intro k h
    simp only [Example.plug,Expr.lbr,Nat.max_le] at h ⊢
    have := ihb (k+1) (by omega)
    exact ⟨iht k h.1,ihv k h.2.1,by omega⟩
  | proj c i t ih =>
    intro k h
    exact ih k h
  | _ => intro k h; simp [Example.plug,Expr.lbr]

def p0 : Level := .param 0
def p1 : Level := .param 1
def eqE (l : Level) (a x y : Expr) : Expr := apps (.const 170 [l]) [a,x,y]
def A : Expr := .fvar 0 (.sort p0)
def B : Expr := .fvar 1 (.sort p1)
def a1 : Expr := .fvar 2 A
def a2 : Expr := .fvar 3 A
def fv : Expr := .fvar 4 (.pi A B)
def hv : Expr := .fvar 5 (eqE p0 A a1 a2)
def goal (x : Expr) : Expr := eqE p1 B (.app fv a1) (.app fv x)
def motiveV : Expr := .lam A (.lam (eqE p0 A a1 (.bvar 0)) (goal (.bvar 1)))
def rflApp (r : Nat) : Expr := apps (.const r [p1]) [B,.app fv a1]

def congrType : Expr := close true [hv,fv,a2,a1,B,A] (goal a2)
def congrValue (r : Nat) : Expr :=
  close false [hv,fv,a2,a1,B,A] (apps (.const 172 [.zero,p0]) [A,a1,motiveV,rflApp r,a2,hv])
def congrName : ConLeche.Name := .str .anonymous "congrArg"
def congrPoint (i r : Nat) : Point := ⟨i,congrName,2,congrType,.theoremDecl (congrValue r)⟩

/-- The exported type of `rfl`. -/
def rflType : Expr := .pi (.sort (.param 0)) (.pi (.bvar 0) (eqE (.param 0) (.bvar 1) (.bvar 0) (.bvar 0)))

/-- `Eq.rec` at the levels `[0,u]`. -/
def recA : Expr := .fvar 0 (.sort p0)
def reca : Expr := .fvar 1 recA
def recb : Expr := .fvar 4 recA
def recMotiveType : Expr := close true [recb] (.pi (eqE p0 recA reca recb) (.sort .zero))
def recMotive : Expr := .fvar 2 recMotiveType
def recMinor : Expr := .fvar 3 (apps recMotive [reca,apps (.const 171 [p0]) [recA,reca]])
def recMajor : Expr := .fvar 5 (eqE p0 recA reca recb)
def recAt : Expr := close true [recMajor,recb,recMinor,recMotive,reca,recA] (apps recMotive [recb,recMajor])

local macro "cgLevels" : tactic => `(tactic|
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

theorem recLevels : LInstS recursorType [.zero,p0] recAt := by
  unfold recursorType recAt recMajor recb recMotive recMotiveType recMinor reca recA
  simp only [VLean.Core.Families.Example.Equality.Relocated.major,VLean.Core.Families.Example.Equality.Relocated.b,VLean.Core.Families.Example.Equality.Relocated.minor,VLean.Core.Families.Example.Equality.Relocated.motive,VLean.Core.Families.Example.Equality.Relocated.motiveType,VLean.Core.Families.Example.Equality.Relocated.a,VLean.Core.Families.Example.Equality.Relocated.A,VLean.Core.Families.Example.Equality.Relocated.target,VLean.Core.Families.Example.Equality.Relocated.refl,VLean.Core.Families.Example.Equality.Relocated.paramType,VLean.Core.Families.Example.Equality.Relocated.familyHead,VLean.Core.Families.Example.Equality.Relocated.reflHead,VLean.Core.Families.Example.Equality.Relocated.u,VLean.Core.Families.Example.Equality.Relocated.v,VLean.Core.Families.Example.Equality.Relocated.prop,VLean.Core.Families.Example.Equality.Relocated.minorType,eqE]
  cgLevels

def eqTyAt (l : Level) : Expr := .pi (.sort l) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))

theorem eqLevels (l : Level) : LInstS Admission.QuotientPackage.eqType [l] (eqTyAt l) := by
  unfold Admission.QuotientPackage.eqType eqTyAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | skip

structure Reads (G : Context) : Prop where
  eqF : G.1.constType 170 1 Admission.QuotientPackage.eqType 0
  eqRec : G.1.constType 172 2 recursorType 0
  eqClass : G.1.natOpClass 170 = 0
  eqElim : G.1.eliminator 170 = false

variable {G : Context}

theorem tEq (s : Reads G) (l : Level) {t x y : Expr} (ct : Core.Check G.1 G.2 t (.sort l))
    (cx : Core.Check G.1 G.2 x t) (cy : Core.Check G.1 G.2 y t)
    (lt : t.lbr = 0) (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (eqE l t x y) (.sort .zero) := by
  have hd : Core.Check G.1 G.2 (.const 170 [l]) (eqTyAt l) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.eqF (eqLevels l) ⟨rfl,rfl⟩)
  have p0' : plug [t] 0 (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) = .pi t (.pi t (.sort .zero)) := by
    simp [plug,NatAddGo.plugClosed [t] lt 0,NatAddGo.plugClosed [t] lt 1]
  have f₁ := appCheck (Γ := G) (A := .sort l) (B := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) hd ct lt (by decide)
    ⟨by simp [Expr.lbr,lt],by simp [p0',Expr.lbr,lt]⟩
  rw [p0'] at f₁
  have p1' : plug [x] 0 (.pi t (.sort .zero)) = .pi t (.sort .zero) := by
    simp [plug,NatAddGo.plugClosed [x] lt 0,NatAddGo.plugClosed [x] lt 1]
  have f₂ := appCheck (Γ := G) (A := t) (B := .pi t (.sort .zero)) f₁ cx lx (by simp [Expr.lbr,lt])
    ⟨by simp [Expr.lbr,lt,lx],by simp [p1',Expr.lbr,lt,lx]⟩
  rw [p1'] at f₂
  have p2' : plug [y] 0 (.sort .zero) = .sort .zero := rfl
  have f₃ := appCheck (Γ := G) (A := t) (B := .sort .zero) f₂ cy ly (by decide)
    ⟨by simp [Expr.lbr,lt,lx,ly],by rw [p2']; rfl⟩
  exact f₃

local macro "cgSimp" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,Example.plug,close,A,B,a1,a2,fv,hv,goal,eqE,apps,motiveV,rflApp,Expr.lbr,Expr.fvb,plug])

theorem tA (G : Context) : Core.Check G.1 G.2 A (.sort p0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tB (G : Context) : Core.Check G.1 G.2 B (.sort p1) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tA1 (G : Context) : Core.Check G.1 G.2 a1 A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tA2 (G : Context) : Core.Check G.1 G.2 a2 A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tF (G : Context) : Core.Check G.1 G.2 fv (.pi A B) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tH (G : Context) : Core.Check G.1 G.2 hv (eqE p0 A a1 a2) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem tFa (G : Context) {x : Expr} (cx : Core.Check G.1 G.2 x A) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app fv x) B :=
  appCheck (Γ := G) (A := A) (B := B) (tF G) cx lx (by decide) ⟨by simp [Expr.lbr,fv,A,B,lx],by simp [Example.plug,Expr.lbr,B]⟩

theorem tGoal (s : Reads G) {x : Expr} (cx : Core.Check G.1 G.2 x A) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (goal x) (.sort .zero) :=
  tEq s p1 (tB G) (tFa G (tA1 G) rfl) (tFa G cx lx) rfl (by simp [Expr.lbr,fv,a1,A,B]) (by simp [Expr.lbr,fv,lx])

theorem tMotive (s : Reads G) : Core.Check G.1 G.2 motiveV
    (.pi A (.pi (eqE p0 A a1 (.bvar 0)) (.sort .zero))) := by
  have x6 : Core.Check G.1 G.2 (.fvar 6 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have dom := tEq s p0 (tA G) (tA1 G) x6 rfl rfl rfl
  have inner := lamBind (G := G) (d := 7) dom (tGoal s x6 rfl) (by decide) ⟨by decide,by decide⟩ (by cgSimp) (by decide) rfl
  exact lamBind (G := G) (d := 6) (tA G) inner (by decide) ⟨by decide,by decide⟩ (by cgSimp) (by decide) rfl

def rflTyAt : Expr := .pi (.sort p1) (.pi (.bvar 0) (eqE p1 (.bvar 1) (.bvar 0) (.bvar 0)))

theorem rflLevels : LInstS rflType [p1] rflTyAt := by
  unfold rflType rflTyAt eqE
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param

theorem tRfl (G : Context) {r : Nat} (h : G.1.constType r 1 rflType 0) :
    Core.Check G.1 G.2 (rflApp r) (eqE p1 B (.app fv a1) (.app fv a1)) := by
  have c0 : Core.Check G.1 G.2 (.const r [p1]) rflTyAt :=
    baseFull (.check_const r 1 0 [p1] _ _ rfl h rflLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort p1) (B := .pi (.bvar 0) (eqE p1 (.bvar 1) (.bvar 0) (.bvar 0))) c0 (tB G) (by decide)
    (by decide) ⟨by simp [Expr.lbr,B],by decide⟩
  exact appCheck (Γ := G) (A := B) (B := eqE p1 B (.bvar 0) (.bvar 0)) c1 (tFa G (tA1 G) rfl) (by decide) (by decide)
    ⟨by simp [Expr.lbr,eqE,apps,B,fv,a1,A],by decide⟩

theorem shapeEq (s : Reads G) (x y z : Expr) : Core.Shape G.1 (eqE p1 x y z) :=
  .shape_const _ 170 [p1] [x,y,z] (IotaWitness.spine 170 [p1] [x,y,z]) s.eqElim (fun h => (h s.eqClass).elim)
    (fun h => by rw [s.eqClass] at h; cases h)

theorem redMotive (x h : Expr) (lx : x.lbr = 0) (lh : h.lbr = 0) :
    Core.Red G.1 G.2 (.app (.app motiveV x) h) (goal x) := by
  have b1 : Core.Red G.1 G.2 (.app motiveV x) (.lam (eqE p0 A a1 x) (goal x)) := by
    have := Recursive.beta (s := G.1) (ds := G.2) lx (a := A)
      (b := .lam (eqE p0 A a1 (.bvar 0)) (goal (.bvar 1))) (by decide)
      ⟨by simp [Expr.lbr,motiveV,goal,eqE,apps,A,B,a1,fv,lx],by simp [Recursive.openOne,Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx]⟩
    simpa [Recursive.openOne,motiveV,goal,eqE,apps,A,B,a1,fv] using this
  have ox : Recursive.openOne h 0 x = x := NatAddGo.openClosed h lx 0
  have b2 : Core.Red G.1 G.2 (.app (.lam (eqE p0 A a1 x) (goal x)) h) (goal x) := by
    have := Recursive.beta (s := G.1) (ds := G.2) lh (a := eqE p0 A a1 x) (b := goal x)
      (by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx])
      ⟨by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx,lh],by simp [Recursive.openOne,Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx,lh,ox]⟩
    simpa [Recursive.openOne,goal,eqE,apps,A,B,a1,fv,ox] using this
  exact baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ h b1 ⟨by simp [Expr.lbr,motiveV,goal,eqE,apps,A,B,a1,fv,lx,lh],
      by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx,lh]⟩)) b2
    ⟨by simp [Expr.lbr,motiveV,goal,eqE,apps,A,B,a1,fv,lx,lh],by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx]⟩)

theorem defMotive (s : Reads G) (x h : Expr) (lx : x.lbr = 0) (lh : h.lbr = 0) :
    Core.DefEq G.1 G.2 (goal x) (.app (.app motiveV x) h) true := by
  have cl1 : (goal x).lbr = 0 := by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx]
  have cl2 : (Expr.app (.app motiveV x) h).lbr = 0 := by simp [Expr.lbr,motiveV,goal,eqE,apps,A,B,a1,fv,lx,lh]
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (redMotive x h lx lh) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeEq s _ _ _) ⟨cl2,cl1,.inr rfl⟩)) ⟨cl1,cl2,.inr rfl⟩)

theorem defMotive' (s : Reads G) (x h : Expr) (lx : x.lbr = 0) (lh : h.lbr = 0) :
    Core.DefEq G.1 G.2 (.app (.app motiveV x) h) (goal x) true := by
  have cl1 : (goal x).lbr = 0 := by simp [Expr.lbr,goal,eqE,apps,A,B,a1,fv,lx]
  have cl2 : (Expr.app (.app motiveV x) h).lbr = 0 := by simp [Expr.lbr,motiveV,goal,eqE,apps,A,B,a1,fv,lx,lh]
  exact baseFull (.defeq_red _ _ _ true true false (redMotive x h lx lh) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeEq s _ _ _) ⟨cl2,cl1,.inr rfl⟩)

local macro "lbrA" : tactic => `(tactic|
  first | decide | rfl | exact Nat.le_of_ble_eq_true rfl)

set_option maxHeartbeats 4000000 in
theorem congrChecked (s : Reads G) {r : Nat} (rf : G.1.constType r 1 rflType 0) :
    ∃ inferred, Core.Check G.1 G.2 (congrValue r) inferred ∧ Converts G inferred congrType := by
  have c0 : Core.Check G.1 G.2 (.const 172 [.zero,p0]) recAt :=
    baseFull (.check_const 172 2 0 [.zero,p0] _ _ rfl s.eqRec recLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .sort p0) c0 (tA G) rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := A) c1 (tA1 G) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) c2 (tMotive s) (by decide) (by decide) ⟨by decide,by decide⟩
  have lr : (rflApp r).lbr = 0 := by simp [rflApp,Expr.lbr,apps,B,fv,a1,A]
  have hr : ∀ x ∈ [rflApp r], x.lbr = 0 := by intro x hx; simp at hx; subst hx; exact lr
  have h2 : ∀ x ∈ [a2], x.lbr = 0 := by intro x hx; simp at hx; subst hx; decide
  have h3 : ∀ x ∈ [hv], x.lbr = 0 := by intro x hx; simp at hx; subst hx; decide
  have c4 := appCheckC (Γ := G) (A' := eqE p1 B (.app fv a1) (.app fv a1)) c3 (tRfl G rf)
    (fun _ => defMotive s a1 (apps (.const 171 [p0]) [A,a1]) rfl rfl) lr (by lbrA) ⟨by lbrA,by lbrA⟩
  have c5 := appCheck (Γ := G) (A := A) c4 (tA2 G) rfl (by lbrA) ⟨by lbrA,by lbrA⟩
  have c6 := appCheck (Γ := G) c5 (tH G) rfl (by lbrA) ⟨by lbrA,by lbrA⟩
  have c6' : Core.Check G.1 G.2 (apps (.const 172 [.zero,p0]) [A,a1,motiveV,rflApp r,a2,hv])
      (.app (.app motiveV a2) hv) := c6
  have dom := tEq s p0 (tA G) (tA1 G) (tA2 G) rfl rfl rfl
  have v5 := lamBind (G := G) (d := 5) dom c6' (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  have v4 := lamBind (G := G) (d := 4) (piCheck (Γ := G) (A := A) (B := B) (tA G) (tB G)
      (w := .imax p0 p1) (by unfold p0 p1; familyImaxFact) rfl) v5 (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  have v3 := lamBind (G := G) (d := 3) (tA G) v4 (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  have v2 := lamBind (G := G) (d := 2) (tA G) v3 (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  have v1 := lamBind (G := G) (d := 1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v2 (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by lbrA) ⟨by lbrA,by lbrA⟩ (by cgSimp) (by lbrA) rfl
  refine ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
              (defMotive' s a2 hv rfl rfl)))))))⟩

open NatAddWitness.PUnitBlock (piAt)

theorem congrFormed (s : Reads G) : HasSort G congrType .zero := by
  have g := tGoal s (tA2 G) rfl
  have p5 := piAt (Γ := G) (d := 5) (A := eqE p0 A a1 a2) (tEq s p0 (tA G) (tA1 G) (tA2 G) rfl rfl rfl) g
    (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p4 := piAt (Γ := G) (d := 4) (A := .pi A B) (piCheck (Γ := G) (A := A) (B := B) (tA G) (tB G)
    (w := .imax p0 p1) (by unfold p0 p1; familyImaxFact) rfl) p5 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p3 := piAt (Γ := G) (d := 3) (A := A) (tA G) p4 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := A) (tA G) p3 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := .sort p1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (A := .sort p0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem congrClosedType : Closed 2 congrType := ⟨rfl,rfl,by decide⟩
set_option maxHeartbeats 4000000 in
theorem congrClosedValue (r : Nat) : Closed 2 (congrValue r) := ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

/-- `congrArg` at slot `i`, with the exported `rfl` at slot `r`. -/
theorem congrStep {reserved : Point → Prop} (s : Reads G) {i r : Nat} (fresh : Fresh G i)
    (rf : G.1.constType r 1 rflType 0) (authentic : reserved (congrPoint i r)) :
    PointStep reserved G (congrPoint i r) (publishPoint G (congrPoint i r)) := by
  obtain ⟨inferred,check,conv⟩ := congrChecked s rf
  refine .admit fresh authentic congrClosedType .zero (congrFormed s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨congrClosedValue r,inferred,check,conv⟩

theorem congrAfter (G : Context) (i r : Nat) :
    (publishPoint G (congrPoint i r)).1.constType i 2 congrType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatDivCongr
