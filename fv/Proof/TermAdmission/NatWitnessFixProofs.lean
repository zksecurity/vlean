/- Exact propositions for the three source theorems used by the
   well-founded Nat implementation. Their address does not bind proofs. -/
import Proof.TermAdmission.NatWitnessFixTypes
import Proof.TermAdmission.NatWitnessFixEager
import Proof.TermAdmission.NatDivisionFuel

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessFixProofs
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L S Z)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (checkN checkS fixedConst)
open NatWitnessFixTypes (measure inv)
open NatDec (ltApp)
open NatDivFuel (add oneTerm)

private abbrev u : Level := .param 0
private abbrev P : Expr := .sort .zero
private def T := Expr.fvar 0 (.sort u)
private def f := Expr.fvar 1 (measure T)
private def F := Expr.const 153 []
private def uf (x : Expr) := Expr.app f x
private def x (i : Nat) := Expr.fvar i T
private def n (i : Nat) := Expr.fvar i N
private def eager (x : Expr) := Expr.app (.const 235 []) x

def zeroType : Expr :=
  .pi (.sort u) (.pi (measure (.bvar 0)) (.pi (.bvar 1)
    (.pi (ltApp (.app (.bvar 1) (.bvar 0)) Z) F)))
def stepType : Expr :=
  .pi (.sort u) (.pi (measure (.bvar 0)) (.pi N (.pi (.bvar 2)
    (.pi (ltApp (.app (.bvar 2) (.bvar 0)) (.app S (.bvar 1)))
      (.pi (.bvar 4) (.pi (inv u (.bvar 5) (.bvar 4) (.bvar 0) (.bvar 2))
        (ltApp (.app (.bvar 5) (.bvar 1)) (.bvar 4))))))))
def startType : Expr :=
  .pi (.sort u) (.pi (measure (.bvar 0)) (.pi (.bvar 1)
    (ltApp (.app (.bvar 1) (.bvar 0)) (eager (add (.app (.bvar 1) (.bvar 0)) oneTerm)))))

def key : ConLeche.Name := .str (.str (.str .anonymous "WellFounded") "Nat") "fix"
def zeroKey := (key.str "go").str "_proof_1"
def stepKey := key.str "_proof_1"
def startKey := key.str "_proof_2"
def zeroProof := WitnessTheoremProxy.proved 236 zeroKey 1 zeroType 237
def stepProof := WitnessTheoremProxy.proved 238 stepKey 1 stepType 239
def startProof := WitnessTheoremProxy.proved 240 startKey 1 startType 241
def zeroProxy := WitnessTheoremProxy.assumption 237 (zeroKey.str "witness") 1 zeroType
def stepProxy := WitnessTheoremProxy.assumption 239 (stepKey.str "witness") 1 stepType
def startProxy := WitnessTheoremProxy.assumption 241 (startKey.str "witness") 1 startType

structure Slots (G : Context) : Prop where
  basis : NatWitnessFixTypes.Slots G
  falseType : G.1.constType 153 0 P 0
  eager : G.1.constType 235 0 (.pi N N) 0
  numOne : Core.Check G.1 G.2 oneTerm N
  add : NatWitnessBinary.Slots G NatDivFuel.addPin 92 97 81

private theorem typeSort (G : Context) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeT (G : Context) : Core.Check G.1 G.2 T (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeX (G : Context) (i : Nat) : Core.Check G.1 G.2 (x i) T :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeN (G : Context) (i : Nat) : Core.Check G.1 G.2 (n i) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeF (G : Context) : Core.Check G.1 G.2 f (measure T) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem formedM {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (measure T) (.sort (.max u L)) :=
  piAt (Γ := G) (d := 8) (typeT G) (checkN s.basis.nat) (by familyImaxFact) (by decide) (by decide) rfl rfl

private theorem fx {G : Context} (i : Nat) : Core.Check G.1 G.2 (uf (x i)) N :=
  appCheck (Γ := G) (A := T) (B := N) (typeF G) (typeX G i) rfl (by decide) ⟨rfl,rfl⟩

private theorem bound {G : Context} (s : Slots G) (i : Nat) :
    Core.Check G.1 G.2 (ltApp (uf (x i)) Z) P :=
  NatDec.typeLt s.basis.order (fx i) (NatAddWitnessCases.checkZ s.basis.nat) rfl rfl

theorem zeroFormed {G : Context} (s : Slots G) : HasSort G zeroType .zero := by
  have tF := fixedConst s.falseType rfl rfl rfl
  have q₃ := piAt (Γ := G) (d := 3) (bound s 2) tF (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₂ := piAt (Γ := G) (d := 2) (typeT G) q₃ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₁ := piAt (Γ := G) (d := 1) (formedM s) q₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeSort G) q₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem stepFormed {G : Context} (s : Slots G) : HasSort G stepType .zero := by
  have q := NatWitnessFixTypes.invTyped s.basis u (typeT G) (typeF G) (typeX G 5) (typeX G 3) rfl rfl rfl rfl
  have sn := appCheck (Γ := G) (A := N) (B := N) (checkS s.basis.nat) (typeN G 2) rfl (by decide) ⟨rfl,rfl⟩
  have h := NatDec.typeLt s.basis.order (fx 3) sn rfl rfl
  have out := NatDec.typeLt s.basis.order (fx 5) (typeN G 2) rfl rfl
  have q₆ := piAt (Γ := G) (d := 6) q out (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₅ := piAt (Γ := G) (d := 5) (typeT G) q₆ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₄ := piAt (Γ := G) (d := 4) h q₅ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₃ := piAt (Γ := G) (d := 3) (typeT G) q₄ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₂ := piAt (Γ := G) (d := 2) (checkN s.basis.nat) q₃ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₁ := piAt (Γ := G) (d := 1) (formedM s) q₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeSort G) q₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem startFormed {G : Context} (s : Slots G) : HasSort G startType .zero := by
  have sum := NatWitnessBinary.checked s.basis.nat s.add (fx 2) s.numOne rfl rfl
  have forced := appCheck (Γ := G) (A := N) (B := N) (fixedConst s.eager rfl rfl rfl)
    sum rfl (by decide) ⟨rfl,rfl⟩
  have out := NatDec.typeLt s.basis.order (fx 2) forced rfl rfl
  have q₂ := piAt (Γ := G) (d := 2) (typeT G) out (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have q₁ := piAt (Γ := G) (d := 1) (formedM s) q₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (typeSort G) q₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

local macro "proofLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .linstls_skip _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param)

theorem zeroLevels : LInstS zeroType [u] zeroType := by unfold zeroType NatWitnessFixTypes.measure; proofLevels
theorem stepLevels : LInstS stepType [u] stepType := by unfold stepType NatWitnessFixTypes.measure inv apps; proofLevels
theorem startLevels : LInstS startType [u] startType := by unfold startType NatWitnessFixTypes.measure; proofLevels

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 1 => some ConLeche.natZeroName
  | 2 => some ConLeche.natSuccName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 96 => some (.str .anonymous "instAddNat")
  | 100 => some (.str (.str .anonymous "HAdd") "hAdd")
  | 101 => some (.str .anonymous "instHAdd")
  | 153 => some ConLeche.falseName
  | 234 => some (.str .anonymous "InvImage")
  | 235 => some NatWitnessFixEager.name
  | _ => none

theorem authenticated :
    Reserved.pointMatches hist zeroProof = true ∧ Reserved.pointMatches hist stepProof = true ∧
    Reserved.pointMatches hist startProof = true := by decide

end VLean.TermAdmission.NatWitnessFixProofs
