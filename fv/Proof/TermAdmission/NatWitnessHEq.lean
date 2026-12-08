import Proof.TermAdmission.HEqReplayShape
import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessHEq
open Core Core.Admission Core.Families
open ReservedHEqShape
open Core.Recursive (baseFull)
open Core.Families.Example (piCheck)

private def sortU0 : Expr := .sort (.param 0)
private def prop : Expr := .sort .zero

private theorem sortChecked {Γ : Context} (u : Level) :
    Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem formerFormed {Γ : Context} : ∃ w, HasSort Γ formerTypeAt w := by
  let A := Expr.fvar 0 sortU0
  have aSort : Core.Check Γ.1 Γ.2 A sortU0 := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have propSort : Core.Check Γ.1 Γ.2 prop (.sort (.succ .zero)) := sortChecked .zero
  let one : Level := .succ .zero
  let wy : Level := .max (.param 0) one
  have yForm : Core.Check Γ.1 Γ.2 (.pi (Expr.fvar 0 sortU0) prop) (.sort wy) := by
    · exact piCheck (Γ := Γ) (A := Expr.fvar 0 sortU0) (B := prop)
        (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) propSort (by familyImaxFact) rfl
  have wyPos : positive wy = true := by simp [wy,one,positive]
  let wb : Level := .max (.succ (.param 0)) wy
  have maxBeta : LMaxS (.succ (.param 0)) wy (.max (.succ (.param 0)) wy) := by
    dsimp [wy,one]
    familyMaxFact
  have betaForm : Core.Check Γ.1 Γ.2
      (.pi sortU0 (.pi (.bvar 0) prop)) (.sort wb) := by
    exact piCheck (Γ := Γ) (A := sortU0) (B := .pi (.bvar 0) prop)
      (sortChecked (.param 0)) yForm (.limax_pos _ _ _ wyPos maxBeta) rfl
  have wbPos : positive wb = true := by simp [wb,positive,wy,one]
  let wa1 : Level := .max (.param 0) wb
  have maxA1 : LMaxS (.param 0) wb (.max (.param 0) wb) := by
    dsimp [wb,wy,one]
    familyMaxFact
  have innerForm : Core.Check Γ.1 Γ.2
      (.pi A (.pi sortU0 (.pi (.bvar 0) prop))) (.sort wa1) := by
    exact piCheck (Γ := Γ) (A := A) (B := .pi sortU0 (.pi (.bvar 0) prop))
      aSort betaForm (.limax_pos _ _ _ wbPos maxA1) rfl
  have wa1Pos : positive wa1 = true := by simp [wa1,positive,wb,wy,one]
  let wF : Level := .max (.succ (.param 0)) wa1
  have maxFinal : LMaxS (.succ (.param 0)) wa1 (.max (.succ (.param 0)) wa1) := by
    dsimp [wa1,wb,wy,one]
    familyMaxFact
  exact ⟨wF,⟨.sort wF,piCheck (Γ := Γ) (A := sortU0)
    (B := .pi (.bvar 0) (.pi sortU0 (.pi (.bvar 0) prop)))
    (sortChecked (.param 0)) innerForm (.limax_pos _ _ _ wa1Pos maxFinal) rfl,.inl rfl⟩⟩

private def AOpen : Expr := .fvar 0 (.sort (.param 1))
private def aOpen : Expr := .fvar 1 AOpen
private def BOpen : Expr := .fvar 4 (.sort (.param 1))
private def bOpen : Expr := .fvar 5 BOpen

private theorem atomicStrips {ann : Nat → Option Nat} {e : Expr}
    (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

private theorem sortStrips {ann : Nat → Option Nat} (u : Level) :
    Strips ann (.sort u) (.sort u) := atomicStrips (by rfl)

private theorem formerOpen {ann : Nat → Option Nat} {Γ : Context} :
    Opens ann Γ false 0
      (.pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (.sort (.param 1)) (.pi (.bvar 0) prop))))
      [AOpen,aOpen,BOpen,bOpen]
      [.sort (.param 1),AOpen,.sort (.param 1),BOpen] prop := by
  refine .pi (.inl rfl) (fun _ => sortStrips _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [AOpen] rfl _ 0 (by decide)) ?_
  refine .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,AOpen,aOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [aOpen] rfl _ 0 (by decide)) ?_
  refine .pi (.inl rfl) (fun _ => sortStrips _) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,BOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [BOpen] rfl _ 0 (by decide)) ?_
  exact .pi (.inl rfl) (fun _ => atomicStrips rfl) (.inl rfl) (.inl rfl)
    ⟨by decide,by decide⟩ (by simp [Core.TermScoped,BOpen,bOpen,Expr.fvb,Expr.lbr]) rfl
    (Core.Families.Example.plugCorrect [bOpen] rfl _ 0 (by decide)) (.nil _ rfl)

/-- The relocated HEq former, constructor, and recursor occupy slots 173–175. -/
def ctor : Constructor :=
  ⟨⟨174,heqReflName,reflTypeAt 173⟩,0,reflRhsAt 173 174⟩

def member : Member :=
  ⟨⟨173,heqName,formerTypeAt⟩,2,[ctor],⟨175,heqName.str "rec",recTypeAt 173 174⟩,true⟩

def block : Block := ⟨1,2,[member],false,true⟩

/-- Authentication checks the exact generated HEq identity at the relocated slots. -/
theorem generatedIdentity : Reserved.blockMatches (canonical []) block = true := by decide

theorem pinnedSourceRecord :
    Reserved.NatData.families.lookup heqName =
      some ⟨[heqLevel],2,(heqName,formerC),[(heqReflName,reflC)]⟩ :=
  heqFamilyRecord

end VLean.TermAdmission.NatWitnessHEq
