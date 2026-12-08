/- Check the canonical Nat.bitwise wrapper and its and/or specializations. -/
import Proof.TermAdmission.NatWitnessBitwise
import Proof.TermAdmission.NatWitnessBoolOps

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessLogic
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open Core.Arithmetic Core.Primitive
open NatAddWitnessCases (checkN fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open NatWitnessBitwise (opT Bl unaryType lamBind)
open EqualityElimination (lamCheck)
open NatWitnessPSigmaNat (pair pairs)

def bitwiseName := ConLeche.natName.str "bitwise"
def bitwiseType := Expr.pi opT NatAddPoint.addType
def bitwiseValue := Expr.lam opT (.lam N (.lam N
  (.app (.app (.const 251 []) (.bvar 2)) (pair (.bvar 1) (.bvar 0)))))
def bitwise : Point := ⟨252,bitwiseName,0,bitwiseType,.definition bitwiseValue⟩

private theorem typeBool {G : Context} (b : G.1.constType 15 0 (.sort L) 0) :
    Core.Check G.1 G.2 Bl (.sort L) :=
  fixedConst b rfl rfl rfl

private theorem typeOp {G : Context} (b : G.1.constType 15 0 (.sort L) 0) :
    Core.Check G.1 G.2 opT (.sort L) := by
  let c := typeBool b
  exact piAt (Γ := G) (d := 0) c
    (piAt (d := 1) c c (.limax_same _) (by decide) (by decide) rfl rfl)
    (.limax_same _) (by decide) (by decide) rfl rfl

private theorem bitwiseBody {G : Context} (s : NatWitnessPSigmaNat.Slots G)
    (b : G.1.constType 15 0 (.sort L) 0) (read : G.1.constType 251 0 unaryType 0) :
    Core.Check G.1 G.2 bitwiseValue bitwiseType := by
  let n := checkN s.nat
  have x := NatWitnessPairRecursion.typeLocal G 1
  have y := NatWitnessPairRecursion.typeLocal G 2
  have p := NatWitnessPSigmaNat.typedPair s x y rfl rfl
  have o : Core.Check G.1 G.2 (.fvar 0 opT) opT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := opT) (B := .pi pairs N) (fixedConst read rfl rfl rfl)
    o rfl (by decide) ⟨rfl,rfl⟩
  have h : Core.Check G.1 G.2 (.app (.app (.const 251 []) (.fvar 0 opT))
      (pair (NatWitnessPairRecursion.natLocal 1) (NatWitnessPairRecursion.natLocal 2))) N :=
    appCheck (Γ := G) (A := pairs) (B := N) f p rfl (by decide) ⟨rfl,rfl⟩
  have l₂ := lamBind (d := 2) n h (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide) rfl
  have l₁ := lamBind (d := 1) n l₂ (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,N,Example.bind]) (by decide) rfl
  exact lamBind (d := 0) (typeOp b) l₁ (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,N,Example.bind]) (by decide) rfl

theorem bitwiseStep {G : Context} {auth : Point → Prop} (s : NatWitnessPSigmaNat.Slots G)
    (b : G.1.constType 15 0 (.sort L) 0) (read : G.1.constType 251 0 unaryType 0)
    (fresh : Fresh G 252) (matched : auth bitwise) : PointStep auth G bitwise (publishPoint G bitwise) := by
  let n := checkN s.nat
  have add : Core.Check G.1 G.2 NatAddPoint.addType (.sort L) :=
    piCheck (Γ := G) (B := .pi N N) n (piCheck (Γ := G) (B := N) n n (.limax_same _) rfl)
      (.limax_same _) rfl
  have formed : Core.Check G.1 G.2 bitwiseType (.sort L) :=
    piCheck (Γ := G) (B := NatAddPoint.addType) (typeOp b) add (.limax_same _) rfl
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L ⟨_,formed,.inl rfl⟩ ?_ (fun _ h => nomatch h)
  intro v hv
  obtain rfl := Option.some.inj hv
  exact ⟨⟨rfl,rfl,by decide⟩,_,bitwiseBody s b read,.inl rfl⟩

def logic (disjunction : Bool) : Point :=
  let c := if disjunction then 220 else 199
  let name := if disjunction then ConLeche.natLorName else ConLeche.natLandName
  ⟨if disjunction then 254 else 253,name,0,NatAddPoint.addType,.definition (.app (.const 252 []) (.const c []))⟩

theorem logicStep {G : Context} {auth : Point → Prop} (disjunction : Bool)
    (n : NatAddWitnessCases.NatSlots G) (b : G.1.constType (if disjunction then 220 else 199) 0 opT 0)
    (read : G.1.constType 252 0 bitwiseType 0)
    (fresh : Fresh G (logic disjunction).index) (matched : auth (logic disjunction)) :
    PointStep auth G (logic disjunction) (publishPoint G (logic disjunction)) := by
  have c := fixedConst b rfl rfl rfl
  have r := fixedConst read rfl rfl rfl
  have t := appCheck (Γ := G) (A := opT) (B := NatAddPoint.addType) r c rfl (by decide) ⟨rfl,rfl⟩
  cases disjunction <;>
    (refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed n) ?_ (fun _ h => nomatch h)
     intro v hv
     obtain rfl := Option.some.inj hv
     exact ⟨⟨rfl,rfl,by decide⟩,_,t,.inl rfl⟩)

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 199 => some NatWitnessBoolOps.andPoint.name
  | 220 => some NatWitnessBoolOps.orPoint.name
  | 230 => some PSigmaBlock.name
  | 231 => some (PSigmaBlock.name.str "mk")
  | 251 => some NatWitnessBitwise.unaryName
  | 252 => some bitwiseName
  | _ => none

theorem authentic : Reserved.pointMatches hist bitwise = true ∧ Reserved.pointMatches hist (logic false) = true ∧
    Reserved.pointMatches hist (logic true) = true := by decide

end VLean.TermAdmission.NatWitnessLogic
