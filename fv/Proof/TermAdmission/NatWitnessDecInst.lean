/- `instDecidableAnd` at slot 343 and `instDecidableOr` at slot 346, each with its proof `_proof_1` as a theorem
(341, 344) over a separately named witness axiom (342, 345). The instance is `Decidable.intro` of the Boolean
operation on the two decisions. -/
import Proof.TermAdmission.NatWitnessCharAux
import Proof.TermAdmission.NatWitnessBoolOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessDecInst
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt)
open NatLeFamily (constAt fvarChecked)
open NatWitnessCharOfNat (dec decInstType)

private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero
def Refl (b p : Expr) : Expr := .app (.app (.const 159 []) b) p
def decideE (p i : Expr) : Expr := apps (.const 165 []) [p,i]

/-- What the instances read from the history. -/
structure Reads (G : Context) : Prop where
  decF : G.1.constType 162 0 DecidableClass.formerType 0
  decideC : G.1.constType 165 0 DecidableClass.projType 0
  ctorC : G.1.constType 163 0 DecidableClass.ctorType 0
  reflC : G.1.constType 159 0 (.pi (.const 15 []) (.pi pr pr)) 0
  andFormer : G.1.constType 334 0 NatWitnessAnd.formerType 0
  orFormer : G.1.constType 337 0 NatWitnessOr.formerType 0
  andOp : G.1.constType 199 0 NatWitnessBoolOps.binaryType 0
  orOp : G.1.constType 220 0 NatWitnessBoolOps.binaryType 0


namespace And

def p0 : Expr := .fvar 0 pr
def q0 : Expr := .fvar 1 pr
def dp0 : Expr := .fvar 2 (dec p0)
def dq0 : Expr := .fvar 3 (dec q0)
def clsE (p q : Expr) : Expr := apps (.const 334 []) [p,q]
def opE (p q dp dq : Expr) : Expr := apps (.const 199 []) [decideE p dp,decideE q dq]
def pf0 : Expr := apps (.const 341 []) [p0,q0,dp0,dq0]

/-- `∀ p q [Decidable p] [Decidable q], Bool.Reflects (op (decide p) (decide q)) (cls p q)`. -/
def proofType : Expr :=
  .pi pr (.pi pr (.pi (dec (.bvar 1)) (.pi (dec (.bvar 1))
    (Refl (opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (clsE (.bvar 3) (.bvar 2))))))
def instType : Expr := decInstType 334
def instValue : Expr :=
  .lam pr (.lam pr (.lam (dec (.bvar 1)) (.lam (dec (.bvar 1))
    (apps (.const 163 []) [clsE (.bvar 3) (.bvar 2),opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0),
      apps (.const 341 []) [.bvar 3,.bvar 2,.bvar 1,.bvar 0]]))))

def instName : ConLeche.Name := .str .anonymous "instDecidableAnd"
def instPoint : Point := ⟨343,instName,0,instType,.definition instValue⟩
def thmName : ConLeche.Name := instName.str "_proof_1"
def witnessName : ConLeche.Name := thmName.str "witness"
def witnessPoint : Point := ⟨342,witnessName,0,proofType,.axiomDecl⟩
def thmPoint : Point := ⟨341,thmName,0,proofType,.theoremDecl (.const 342 [])⟩

section Checking
variable {G : Context}

local macro "side" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,Example.plug,Refl,decideE,opE,clsE,dec,p0,q0,dp0,dq0,pf0,apps,pr] <;> decide)

theorem tP : Core.Check G.1 G.2 p0 pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tQ : Core.Check G.1 G.2 q0 pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tDecP (s : Reads G) : Core.Check G.1 G.2 (dec p0) (.sort one) :=
  appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) tP rfl (by decide) ⟨rfl,rfl⟩
theorem tDecQ (s : Reads G) : Core.Check G.1 G.2 (dec q0) (.sort one) :=
  appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) tQ rfl (by decide) ⟨rfl,rfl⟩
theorem tDp : Core.Check G.1 G.2 dp0 (dec p0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tDq : Core.Check G.1 G.2 dq0 (dec q0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem tDecideP (s : Reads G) : Core.Check G.1 G.2 (decideE p0 dp0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.decideC rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec p0) a1 tDp (by decide) (by decide) ⟨by decide,by decide⟩

theorem tDecideQ (s : Reads G) : Core.Check G.1 G.2 (decideE q0 dq0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.decideC rfl rfl rfl) tQ rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec q0) a1 tDq (by decide) (by decide) ⟨by decide,by decide⟩

theorem tCls (s : Reads G) : Core.Check G.1 G.2 (clsE p0 q0) pr := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.andFormer rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := pr) a1 tQ rfl (by decide) ⟨by decide,by decide⟩

theorem tOp (s : Reads G) : Core.Check G.1 G.2 (opE p0 q0 dp0 dq0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := .const 15 []) (constAt s.andOp rfl rfl rfl) (tDecideP s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := .const 15 []) a1 (tDecideQ s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem tRefl (s : Reads G) : Core.Check G.1 G.2 (Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) pr := by
  have a1 := appCheck (Γ := G) (A := .const 15 []) (constAt s.reflC rfl rfl rfl) (tOp s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := pr) a1 (tCls s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem proofFormed (s : Reads G) : HasSort G proofType .zero := by
  have p3 := piAt (Γ := G) (d := 3) (A := dec q0) (B := Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) (k := .zero)
    (tDecQ s) (tRefl s) (.limax_zero_r _) (by side) (by side) (by side) (by side)
  have p2 := piAt (Γ := G) (d := 2) (A := dec p0) (k := .zero) (tDecP s) p3 (.limax_zero_r _)
    (by side) (by side) (by side) (by side)
  have p1 := piAt (Γ := G) (d := 1) (A := pr) (k := .zero) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (.limax_zero_r _)
    (by side) (by side) (by side) (by side)
  exact ⟨_,piAt (Γ := G) (d := 0) (A := pr) (k := .zero) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_zero_r _)
    (by side) (by side) (by side) (by side),.inl rfl⟩

theorem proofClosed : Closed 0 proofType := ⟨rfl,rfl,by simp [proofType,Refl,opE,clsE,decideE,dec,apps,exprLpb,lpb,pr]⟩

theorem witnessStep {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 342) (matched : auth witnessPoint) :
    PointStep auth G witnessPoint (publishPoint G witnessPoint) :=
  .admit fresh matched proofClosed .zero (proofFormed s) (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem thmStep {auth : Point → Prop} (s : Reads G) (witness : G.1.constType 342 0 proofType 0)
    (fresh : Fresh G 341) (matched : auth thmPoint) :
    PointStep auth G thmPoint (publishPoint G thmPoint) := by
  refine .admit fresh matched proofClosed .zero (proofFormed s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  refine ⟨⟨rfl,rfl,by simp [exprLpb]⟩,proofType,?_,.inl rfl⟩
  exact constAt witness rfl (by simp [proofType,Refl,opE,clsE,decideE,dec,apps,exprLpb,lpb,pr]) rfl

theorem tPf (s : Reads G) (pf : G.1.constType 341 0 proofType 0) :
    Core.Check G.1 G.2 pf0 (Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt pf rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 tQ rfl (by decide) ⟨by decide,by decide⟩
  have a3 := appCheck (Γ := G) (A := dec p0) a2 tDp (by decide) (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec q0) a3 tDq (by decide) (by decide) ⟨by decide,by decide⟩

theorem instFormed (s : Reads G) : ∃ w, HasSort G instType w := by
  have body : Core.Check G.1 G.2 (dec (clsE p0 q0)) (.sort one) :=
    appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) (tCls s) (by decide) (by decide) ⟨by decide,by decide⟩
  have p3 := piAt (Γ := G) (d := 3) (A := dec q0) (B := dec (clsE p0 q0)) (k := one) (tDecQ s) body (.limax_same _)
    (by side) (by side) (by side) (by side)
  have p2 := piAt (Γ := G) (d := 2) (A := dec p0) (k := one) (tDecP s) p3 (.limax_same _)
    (by side) (by side) (by side) (by side)
  have p1 := piAt (Γ := G) (d := 1) (A := pr) (k := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (.limax_same _)
    (by side) (by side) (by side) (by side)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := pr) (k := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_same _)
    (by side) (by side) (by side) (by side),.inl rfl⟩

local macro "lscope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,Refl,decideE,opE,clsE,dec,p0,q0,dp0,dq0,pf0,apps,pr,Expr.lbr])

theorem instChecked (s : Reads G) (pf : G.1.constType 341 0 proofType 0) :
    Core.Check G.1 G.2 instValue instType := by
  have c1 := appCheck (Γ := G) (A := pr) (constAt s.ctorC rfl rfl rfl) (tCls s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .const 15 []) c1 (tOp s) (by decide) (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) c2 (tPf s pf) (by decide) (by decide)
    ⟨by decide,by decide⟩
  open EqualityElimination in
  have l3 := lamCheck (Γ := G) (D := dec q0) (d := 3)
    (b := apps (.const 163 []) [clsE p0 q0,opE p0 q0 dp0 (.bvar 0),apps (.const 341 []) [p0,q0,dp0,.bvar 0]])
    (T := dec (clsE p0 q0)) (l := one) (tDecQ s) c3 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  have l2 := lamCheck (Γ := G) (D := dec p0) (d := 2)
    (b := .lam (dec q0) (apps (.const 163 []) [clsE p0 q0,opE p0 q0 (.bvar 1) (.bvar 0),
      apps (.const 341 []) [p0,q0,.bvar 1,.bvar 0]]))
    (l := one) (tDecP s) l3 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := pr) (d := 1)
    (b := .lam (dec p0) (.lam (dec (.bvar 1)) (apps (.const 163 []) [clsE p0 (.bvar 2),opE p0 (.bvar 2) (.bvar 1) (.bvar 0),
      apps (.const 341 []) [p0,.bvar 2,.bvar 1,.bvar 0]])))
    (l := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l2 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := pr) (d := 0)
    (b := .lam pr (.lam (dec (.bvar 1)) (.lam (dec (.bvar 1)) (apps (.const 163 []) [clsE (.bvar 3) (.bvar 2),
      opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0),apps (.const 341 []) [.bvar 3,.bvar 2,.bvar 1,.bvar 0]]))))
    (l := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l1 (by side) ⟨by side,by side⟩ (by lscope) (by side)

theorem instStep {auth : Point → Prop} (s : Reads G) (pf : G.1.constType 341 0 proofType 0)
    (fresh : Fresh G 343) (matched : auth instPoint) : PointStep auth G instPoint (publishPoint G instPoint) := by
  obtain ⟨w,formed⟩ := instFormed s
  refine .admit fresh matched ⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instType,decInstType,dec,apps,pr]⟩ w formed ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instValue,clsE,opE,decideE,dec,apps,pr]⟩,instType,instChecked s pf,.inl rfl⟩

end Checking

end And

namespace Or

def p0 : Expr := .fvar 0 pr
def q0 : Expr := .fvar 1 pr
def dp0 : Expr := .fvar 2 (dec p0)
def dq0 : Expr := .fvar 3 (dec q0)
def clsE (p q : Expr) : Expr := apps (.const 337 []) [p,q]
def opE (p q dp dq : Expr) : Expr := apps (.const 220 []) [decideE p dp,decideE q dq]
def pf0 : Expr := apps (.const 344 []) [p0,q0,dp0,dq0]

/-- `∀ p q [Decidable p] [Decidable q], Bool.Reflects (op (decide p) (decide q)) (cls p q)`. -/
def proofType : Expr :=
  .pi pr (.pi pr (.pi (dec (.bvar 1)) (.pi (dec (.bvar 1))
    (Refl (opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (clsE (.bvar 3) (.bvar 2))))))
def instType : Expr := decInstType 337
def instValue : Expr :=
  .lam pr (.lam pr (.lam (dec (.bvar 1)) (.lam (dec (.bvar 1))
    (apps (.const 163 []) [clsE (.bvar 3) (.bvar 2),opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0),
      apps (.const 344 []) [.bvar 3,.bvar 2,.bvar 1,.bvar 0]]))))

def instName : ConLeche.Name := .str .anonymous "instDecidableOr"
def instPoint : Point := ⟨346,instName,0,instType,.definition instValue⟩
def thmName : ConLeche.Name := instName.str "_proof_1"
def witnessName : ConLeche.Name := thmName.str "witness"
def witnessPoint : Point := ⟨345,witnessName,0,proofType,.axiomDecl⟩
def thmPoint : Point := ⟨344,thmName,0,proofType,.theoremDecl (.const 345 [])⟩

section Checking
variable {G : Context}

local macro "side" : tactic => `(tactic|
  simp [Expr.fvb,Expr.lbr,Example.bind,Example.plug,Refl,decideE,opE,clsE,dec,p0,q0,dp0,dq0,pf0,apps,pr] <;> decide)

theorem tP : Core.Check G.1 G.2 p0 pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tQ : Core.Check G.1 G.2 q0 pr := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tDecP (s : Reads G) : Core.Check G.1 G.2 (dec p0) (.sort one) :=
  appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) tP rfl (by decide) ⟨rfl,rfl⟩
theorem tDecQ (s : Reads G) : Core.Check G.1 G.2 (dec q0) (.sort one) :=
  appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) tQ rfl (by decide) ⟨rfl,rfl⟩
theorem tDp : Core.Check G.1 G.2 dp0 (dec p0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
theorem tDq : Core.Check G.1 G.2 dq0 (dec q0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem tDecideP (s : Reads G) : Core.Check G.1 G.2 (decideE p0 dp0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.decideC rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec p0) a1 tDp (by decide) (by decide) ⟨by decide,by decide⟩

theorem tDecideQ (s : Reads G) : Core.Check G.1 G.2 (decideE q0 dq0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.decideC rfl rfl rfl) tQ rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec q0) a1 tDq (by decide) (by decide) ⟨by decide,by decide⟩

theorem tCls (s : Reads G) : Core.Check G.1 G.2 (clsE p0 q0) pr := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.orFormer rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := pr) a1 tQ rfl (by decide) ⟨by decide,by decide⟩

theorem tOp (s : Reads G) : Core.Check G.1 G.2 (opE p0 q0 dp0 dq0) (.const 15 []) := by
  have a1 := appCheck (Γ := G) (A := .const 15 []) (constAt s.orOp rfl rfl rfl) (tDecideP s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := .const 15 []) a1 (tDecideQ s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem tRefl (s : Reads G) : Core.Check G.1 G.2 (Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) pr := by
  have a1 := appCheck (Γ := G) (A := .const 15 []) (constAt s.reflC rfl rfl rfl) (tOp s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := pr) a1 (tCls s) (by decide) (by decide) ⟨by decide,by decide⟩

theorem proofFormed (s : Reads G) : HasSort G proofType .zero := by
  have p3 := piAt (Γ := G) (d := 3) (A := dec q0) (B := Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) (k := .zero)
    (tDecQ s) (tRefl s) (.limax_zero_r _) (by side) (by side) (by side) (by side)
  have p2 := piAt (Γ := G) (d := 2) (A := dec p0) (k := .zero) (tDecP s) p3 (.limax_zero_r _)
    (by side) (by side) (by side) (by side)
  have p1 := piAt (Γ := G) (d := 1) (A := pr) (k := .zero) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (.limax_zero_r _)
    (by side) (by side) (by side) (by side)
  exact ⟨_,piAt (Γ := G) (d := 0) (A := pr) (k := .zero) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_zero_r _)
    (by side) (by side) (by side) (by side),.inl rfl⟩

theorem proofClosed : Closed 0 proofType := ⟨rfl,rfl,by simp [proofType,Refl,opE,clsE,decideE,dec,apps,exprLpb,lpb,pr]⟩

theorem witnessStep {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 345) (matched : auth witnessPoint) :
    PointStep auth G witnessPoint (publishPoint G witnessPoint) :=
  .admit fresh matched proofClosed .zero (proofFormed s) (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem thmStep {auth : Point → Prop} (s : Reads G) (witness : G.1.constType 345 0 proofType 0)
    (fresh : Fresh G 344) (matched : auth thmPoint) :
    PointStep auth G thmPoint (publishPoint G thmPoint) := by
  refine .admit fresh matched proofClosed .zero (proofFormed s) ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  refine ⟨⟨rfl,rfl,by simp [exprLpb]⟩,proofType,?_,.inl rfl⟩
  exact constAt witness rfl (by simp [proofType,Refl,opE,clsE,decideE,dec,apps,exprLpb,lpb,pr]) rfl

theorem tPf (s : Reads G) (pf : G.1.constType 344 0 proofType 0) :
    Core.Check G.1 G.2 pf0 (Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) := by
  have a1 := appCheck (Γ := G) (A := pr) (constAt pf rfl rfl rfl) tP rfl (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 tQ rfl (by decide) ⟨by decide,by decide⟩
  have a3 := appCheck (Γ := G) (A := dec p0) a2 tDp (by decide) (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := dec q0) a3 tDq (by decide) (by decide) ⟨by decide,by decide⟩

theorem instFormed (s : Reads G) : ∃ w, HasSort G instType w := by
  have body : Core.Check G.1 G.2 (dec (clsE p0 q0)) (.sort one) :=
    appCheck (Γ := G) (A := pr) (constAt s.decF rfl rfl rfl) (tCls s) (by decide) (by decide) ⟨by decide,by decide⟩
  have p3 := piAt (Γ := G) (d := 3) (A := dec q0) (B := dec (clsE p0 q0)) (k := one) (tDecQ s) body (.limax_same _)
    (by side) (by side) (by side) (by side)
  have p2 := piAt (Γ := G) (d := 2) (A := dec p0) (k := one) (tDecP s) p3 (.limax_same _)
    (by side) (by side) (by side) (by side)
  have p1 := piAt (Γ := G) (d := 1) (A := pr) (k := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (.limax_same _)
    (by side) (by side) (by side) (by side)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := pr) (k := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (.limax_same _)
    (by side) (by side) (by side) (by side),.inl rfl⟩

local macro "lscope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,Refl,decideE,opE,clsE,dec,p0,q0,dp0,dq0,pf0,apps,pr,Expr.lbr])

theorem instChecked (s : Reads G) (pf : G.1.constType 344 0 proofType 0) :
    Core.Check G.1 G.2 instValue instType := by
  have c1 := appCheck (Γ := G) (A := pr) (constAt s.ctorC rfl rfl rfl) (tCls s) (by decide) (by decide)
    ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .const 15 []) c1 (tOp s) (by decide) (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := Refl (opE p0 q0 dp0 dq0) (clsE p0 q0)) c2 (tPf s pf) (by decide) (by decide)
    ⟨by decide,by decide⟩
  open EqualityElimination in
  have l3 := lamCheck (Γ := G) (D := dec q0) (d := 3)
    (b := apps (.const 163 []) [clsE p0 q0,opE p0 q0 dp0 (.bvar 0),apps (.const 344 []) [p0,q0,dp0,.bvar 0]])
    (T := dec (clsE p0 q0)) (l := one) (tDecQ s) c3 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  have l2 := lamCheck (Γ := G) (D := dec p0) (d := 2)
    (b := .lam (dec q0) (apps (.const 163 []) [clsE p0 q0,opE p0 q0 (.bvar 1) (.bvar 0),
      apps (.const 344 []) [p0,q0,.bvar 1,.bvar 0]]))
    (l := one) (tDecP s) l3 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  have l1 := lamCheck (Γ := G) (D := pr) (d := 1)
    (b := .lam (dec p0) (.lam (dec (.bvar 1)) (apps (.const 163 []) [clsE p0 (.bvar 2),opE p0 (.bvar 2) (.bvar 1) (.bvar 0),
      apps (.const 344 []) [p0,.bvar 2,.bvar 1,.bvar 0]])))
    (l := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l2 (by side) ⟨by side,by side⟩ (by lscope) (by side)
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := pr) (d := 0)
    (b := .lam pr (.lam (dec (.bvar 1)) (.lam (dec (.bvar 1)) (apps (.const 163 []) [clsE (.bvar 3) (.bvar 2),
      opE (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0),apps (.const 344 []) [.bvar 3,.bvar 2,.bvar 1,.bvar 0]]))))
    (l := one) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) l1 (by side) ⟨by side,by side⟩ (by lscope) (by side)

theorem instStep {auth : Point → Prop} (s : Reads G) (pf : G.1.constType 344 0 proofType 0)
    (fresh : Fresh G 346) (matched : auth instPoint) : PointStep auth G instPoint (publishPoint G instPoint) := by
  obtain ⟨w,formed⟩ := instFormed s
  refine .admit fresh matched ⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instType,decInstType,dec,apps,pr]⟩ w formed ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [exprLpb,lpb,instPoint,instValue,clsE,opE,decideE,dec,apps,pr]⟩,instType,instChecked s pf,.inl rfl⟩

end Checking

end Or

/-- The exported names of every slot the two instances and their theorems read. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 15 then some (root "Bool")
  else if i = 159 then some ((root "Bool").str "Reflects")
  else if i = 162 then some (root "Decidable")
  else if i = 163 then some ((root "Decidable").str "intro")
  else if i = 165 then some ((root "Decidable").str "decide")
  else if i = 199 then some ((root "Bool").str "and")
  else if i = 220 then some ((root "Bool").str "or")
  else if i = 334 then some (root "And")
  else if i = 337 then some (root "Or")
  else if i = 341 then some ((root "instDecidableAnd").str "_proof_1")
  else if i = 344 then some ((root "instDecidableOr").str "_proof_1") else none

theorem andInstMatched : Reserved.pointMatches names And.instPoint = true := by decide
theorem andThmMatched : Reserved.pointMatches names And.thmPoint = true := by decide
theorem orInstMatched : Reserved.pointMatches names Or.instPoint = true := by decide
theorem orThmMatched : Reserved.pointMatches names Or.thmPoint = true := by decide

end VLean.TermAdmission.NatWitnessDecInst
