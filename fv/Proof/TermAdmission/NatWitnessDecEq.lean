/- The exported Nat and Bool equality deciders package their comparison and
   the authenticated proof type in Decidable.intro. Their witness proofs
   are object-language axioms under separate fresh names. -/
import Proof.TermAdmission.WitnessTheoremProxy
import Proof.TermAdmission.NatModuloNamedPattern
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessDecEq
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero
private abbrev B : Expr := .const 15 []
private def data (isBool : Bool) : Expr := .const (if isBool then 15 else 0) []
private def comparison (isBool : Bool) : Nat := if isBool then 198 else 26
private def thmIndex (isBool : Bool) : Nat := if isBool then 129 else 126
private def proxyIndex (isBool : Bool) : Nat := if isBool then 128 else 125
private def decIndex (isBool : Bool) : Nat := if isBool then 130 else 127
private def dataName (isBool : Bool) : ConLeche.Name :=
  if isBool then ConLeche.boolName else ConLeche.natName
def eqName (isBool : Bool) := (dataName isBool).str "decEq"
def proofName (isBool : Bool) := (eqName isBool).str "_proof_1"
def proxyName (isBool : Bool) := (proofName isBool).str "witness"

private def refl (b p : Expr) := apps (.const 159 []) [b,p]
private def eqN (k : Bool) (x y : Expr) := NatModuloNamedPattern.eq L (data k) x y
private def beq (k : Bool) (x y : Expr) := apps (.const (comparison k) []) [x,y]
private def pr (k : Bool) (x y : Expr) := refl (beq k x y) (eqN k x y)
private def dec (p : Expr) := Expr.app (.const 162 []) p
private def x (k : Bool) := Expr.fvar 0 (data k)
private def y (k : Bool) := Expr.fvar 1 (data k)

def proofType (k : Bool) : Expr := .pi (data k) (.pi (data k) (pr k (.bvar 1) (.bvar 0)))
def decType (k : Bool) : Expr := .pi (data k) (.pi (data k) (dec (eqN k (.bvar 1) (.bvar 0))))
def decValue (k : Bool) : Expr :=
  .lam (data k) (.lam (data k) (apps (.const 163 [])
    [eqN k (.bvar 1) (.bvar 0),beq k (.bvar 1) (.bvar 0),apps (.const (thmIndex k) []) [.bvar 1,.bvar 0]]))
def proxy (k : Bool) := WitnessTheoremProxy.assumption (proxyIndex k) (proxyName k) 0 (proofType k)
def proofPoint (k : Bool) := WitnessTheoremProxy.proved (thmIndex k) (proofName k) 0 (proofType k) (proxyIndex k)
def decPoint (k : Bool) : Point := ⟨decIndex k,eqName k,0,decType k,.definition (decValue k)⟩

structure Reads (k : Bool) (G : Context) : Prop where
  former : G.1.constType (if k then 15 else 0) 0 (.sort L) 0
  compare : G.1.constType (comparison k) 0 (.pi (data k) (.pi (data k) B)) 0
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  reflects : G.1.constType 159 0 (.pi B (.pi P P)) 0
  decFormer : G.1.constType 162 0 DecidableClass.formerType 0
  decCtor : G.1.constType 163 0 DecidableClass.ctorType 0

private theorem typeX (G : Context) (k : Bool) : Core.Check G.1 G.2 (x k) (data k) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeY (G : Context) (k : Bool) : Core.Check G.1 G.2 (y k) (data k) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeData {G : Context} {k : Bool} (s : Reads k G) :
    Core.Check G.1 G.2 (data k) (.sort L) := fixedConst s.former rfl rfl rfl

private theorem typeCompare {G : Context} {k : Bool} (s : Reads k G) :
    Core.Check G.1 G.2 (beq k (x k) (y k)) B := by
  have f := appCheck (Γ := G) (A := data k) (B := .pi (data k) B) (fixedConst s.compare rfl rfl rfl)
    (typeX G k) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := data k) (B := B) f (typeY G k) rfl (by decide) ⟨rfl,rfl⟩

private theorem typeEq {G : Context} {k : Bool} (s : Reads k G) :
    Core.Check G.1 G.2 (eqN k (x k) (y k)) P :=
  NatModuloNamedPattern.typedEq s.eq L (typeData s) (typeX G k) (typeY G k) rfl rfl rfl

private theorem typeReflects {G : Context} {k : Bool} (s : Reads k G) :
    Core.Check G.1 G.2 (pr k (x k) (y k)) P := by
  have f := appCheck (Γ := G) (A := B) (B := .pi P P) (fixedConst s.reflects rfl rfl rfl)
    (typeCompare s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := P) (B := P) f (typeEq s) rfl (by decide) ⟨rfl,rfl⟩

theorem formedProof {G : Context} {k : Bool} (s : Reads k G) : HasSort G (proofType k) .zero := by
  have f := piAt (Γ := G) (d := 1) (typeData s) (typeReflects s) (.limax_zero_r _)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeData s) f (.limax_zero_r _)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl,.inl rfl⟩

theorem proxyStep {G : Context} {k : Bool} {auth : Point → Prop} (s : Reads k G)
    (fresh : Fresh G (proxy k).index) (matched : auth (proxy k)) :
    PointStep auth G (proxy k) (publishPoint G (proxy k)) :=
  WitnessTheoremProxy.assumptionStep fresh ⟨rfl,rfl,of_decide_eq_true rfl⟩ (formedProof s) matched

theorem proofStep {G : Context} {k : Bool} {auth : Point → Prop} (s : Reads k G)
    (read : G.1.constType (proxyIndex k) 0 (proofType k) 0)
    (fresh : Fresh G (proofPoint k).index) (matched : auth (proofPoint k)) :
    PointStep auth G (proofPoint k) (publishPoint G (proofPoint k)) :=
  WitnessTheoremProxy.theoremStep fresh ⟨rfl,rfl,of_decide_eq_true rfl⟩ (formedProof s)
    rfl read (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl,of_decide_eq_true rfl⟩ matched

theorem formedDec {G : Context} {k : Bool} (s : Reads k G) : HasSort G (decType k) L := by
  have body : Core.Check G.1 G.2 (dec (eqN k (x k) (y k))) (.sort L) :=
    appCheck (Γ := G) (A := P) (B := .sort L) (fixedConst s.decFormer rfl rfl rfl) (typeEq s)
      rfl (by decide) ⟨rfl,rfl⟩
  have f := piAt (Γ := G) (d := 1) (typeData s) body (.limax_same _)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeData s) f (.limax_same _)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) rfl rfl,.inl rfl⟩

theorem checkedDec {G : Context} {k : Bool} (s : Reads k G) (hit : G.1.constType (thmIndex k) 0 (proofType k) 0) :
    Core.Check G.1 G.2 (decValue k) (decType k) := by
  have f := appCheck (Γ := G) (A := data k) (B := .pi (data k) (pr k (.bvar 1) (.bvar 0)))
    (fixedConst hit rfl rfl rfl) (typeX G k) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (apps (.const (thmIndex k) []) [x k,y k]) (pr k (x k) (y k)) :=
    appCheck (Γ := G) (A := data k) (B := pr k (x k) (.bvar 0)) f (typeY G k) rfl
      (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have t := appCheck (Γ := G) (A := P) (B := _) (fixedConst s.decCtor rfl rfl rfl)
    (typeEq s) rfl (by decide) ⟨rfl,rfl⟩
  have v := appCheck (Γ := G) (A := B) (B := _) t (typeCompare s) rfl
    (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  let body := apps (.const 163 []) [eqN k (x k) (y k),beq k (x k) (y k),apps (.const (thmIndex k) []) [x k,y k]]
  have bodyTyped : Core.Check G.1 G.2 body (dec (eqN k (x k) (y k))) :=
    appCheck (Γ := G) (A := pr k (x k) (y k)) (B := dec (eqN k (x k) (y k))) v g rfl
      (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have i := lamCheck (Γ := G) (D := data k) (d := 1) (b := Example.bind 1 0 body)
    (typeData s) (by exact bodyTyped) (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,data,eqN,NatModuloNamedPattern.eq,apps,x,y,dec]) (of_decide_eq_true rfl)
  exact lamCheck (Γ := G) (D := data k) (d := 0) (b := Example.bind 0 0 (.lam (data k) (Example.bind 1 0 body)))
    (typeData s) (by exact i) (of_decide_eq_true rfl) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,data,eqN,NatModuloNamedPattern.eq,apps,x,y,dec]) (of_decide_eq_true rfl)

theorem decStep {G : Context} {k : Bool} {auth : Point → Prop} (s : Reads k G)
    (hit : G.1.constType (thmIndex k) 0 (proofType k) 0)
    (fresh : Fresh G (decPoint k).index) (matched : auth (decPoint k)) :
    PointStep auth G (decPoint k) (publishPoint G (decPoint k)) := by
  refine .admit fresh matched ⟨rfl,rfl,of_decide_eq_true rfl⟩ L (formedDec s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : decValue k = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,of_decide_eq_true rfl⟩,decType k,checkedDec s hit,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 26 => some ConLeche.natBeqName
  | 126 => some (proofName false)
  | 129 => some (proofName true)
  | 159 => some (.str ConLeche.boolName "Reflects")
  | 162 => some (.str .anonymous "Decidable")
  | 163 => some (.str (.str .anonymous "Decidable") "intro")
  | 170 => some ConLeche.eqName
  | 198 => some (.str ConLeche.boolName "beq")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated (k : Bool) :
    Reserved.pointMatches reference (proofPoint k) = true ∧ Reserved.pointMatches reference (decPoint k) = true := by
  cases k <;> decide

end VLean.TermAdmission.NatWitnessDecEq
