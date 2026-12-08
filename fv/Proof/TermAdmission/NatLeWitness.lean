/- The exact Nat.le family at slots 65 to 68 admitted after the canonical Nat block at 0 to 3. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatLeFamily
import Proof.TermAdmission.NatLeCasesOn
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.NatAddWitnessCases
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatLeWitness
open Core Core.Admission Core.Families
open NatAddWitness
open NatLeFamily (block entries)

abbrev lePrior : List Declaration := .family block :: natPrior
abbrev leRoles := Reserved.roles (canonical natPrior)
abbrev leContext : Context := published leRoles natContext block

theorem leAuthenticated : Reserved.blockMatches (canonical natPrior) block = true := by decide
theorem annotationsNone (i : Nat) (h : i = 0 ∨ i = 65) : Reserved.annotations (canonical natPrior) i = none := by
  rcases h with rfl | rfl <;> decide

theorem fresh : ∀ e ∈ block.entries, Fresh natContext e.constant.index := by
  intro e mem
  rw [entries] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact freshIndex reachesNat (by decide)

theorem newNames : NewNames natPrior (.family block) := by
  apply NatBleWitness.freshFamilyNames
  intro e he
  rw [entries] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem reachesLe : Admits lePrior leContext :=
  .family reachesNat fresh newNames (fun _ _ _ => leAuthenticated)
    (NatLeFamily.familyStep NatAddWitnessCases.natSlotsBefore.former NatAddWitnessCases.natSlotsBefore.succ
      (annotationsNone 0 (.inl rfl)) (annotationsNone 65 (.inr rfl)))


theorem leFormerAt : leContext.1.constType 65 0 NatLeFamily.formerType 0 :=
  NatLeFamily.storedF (roles := leRoles) (.head _)
theorem leReflAt : leContext.1.constType 66 0 NatLeFamily.reflType 0 :=
  NatLeFamily.storedRefl (roles := leRoles) (.tail _ (.head _))
theorem leStepAt : leContext.1.constType 67 0 NatLeFamily.stepType 0 :=
  NatLeFamily.storedStep (roles := leRoles) (.tail _ (.tail _ (.head _)))
theorem leRecAt : leContext.1.constType 68 0 NatLeFamily.recType 0 :=
  NatLeFamily.storedRec (roles := leRoles) (.tail _ (.tail _ (.tail _ (.head _))))

theorem leCovered : ∀ d ∈ lePrior, Covered d := by
  intro d mem
  simp only [lePrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · left
    intro e mem
    rw [entries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)

theorem leModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate lePrior)) := by
  have ax : AxiomHypothesis V lePrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [lePrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq <;> cases eq)
  exact coveredSoundness V leContext ⟨lePrior,reachesLe⟩ leCovered ax

/-- The exact `Nat.le` family at slots 65 to 68 over the canonical Nat block, with a model. -/
theorem reservedNatLeWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      Declaration.family block ∈ h.declarations ∧
      canonical h.declarations 65 = some NatLeFamily.root ∧
      canonical h.declarations 66 = some (NatLeFamily.root.str "refl") ∧
      canonical h.declarations 67 = some (NatLeFamily.root.str "step") ∧
      canonical h.declarations 68 = some (NatLeFamily.root.str "rec") ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      Γ.1.constType 65 0 NatLeFamily.formerType 0 ∧ Γ.1.constType 66 0 NatLeFamily.reflType 0 ∧
      Γ.1.constType 67 0 NatLeFamily.stepType 0 ∧ Γ.1.constType 68 0 NatLeFamily.recType 0 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨lePrior,reachesLe⟩,.head _,by decide,by decide,by decide,by decide,by decide,
    leFormerAt,leReflAt,leStepAt,leRecAt,leCovered,leModel⟩


abbrev casesPrior : List Declaration := .point NatLeFamily.casesPoint :: lePrior
abbrev casesContext : Context := publishPoint leContext NatLeFamily.casesPoint

theorem leSlots : NatLeFamily.Slots leContext :=
  ⟨.inl NatAddWitnessCases.natSlotsBefore.former,.inl NatAddWitnessCases.natSlotsBefore.succ,
    leFormerAt,leReflAt,leStepAt,leRecAt⟩

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesLe (freshName (by decide))
    (NatLeFamily.casesStepFor lePrior leSlots (freshIndex reachesLe (by decide))).dispatch


theorem casesCovered : ∀ d ∈ casesPrior, Covered d := by
  intro d mem
  change d ∈ Declaration.point NatLeFamily.casesPoint :: lePrior at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · intro h; exact ((by decide : NatLeFamily.casesPoint.name ∉ Reserved.protectedNames) h).elim
  · exact leCovered d mem

theorem casesModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate casesPrior)) := by
  have ax : AxiomHypothesis V casesPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [casesPrior,lePrior,natPrior,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq <;> cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V casesContext ⟨casesPrior,reachesCases⟩ casesCovered ax

/-- The exact `Nat.le` family and its `casesOn` at slots 65 to 69, with a model. -/
theorem reservedNatLeCasesWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      Declaration.family block ∈ h.declarations ∧
      Declaration.point NatLeFamily.casesPoint ∈ h.declarations ∧
      canonical h.declarations 65 = some NatLeFamily.root ∧
      canonical h.declarations 69 = some NatLeFamily.casesName ∧
      Γ.1.constType 69 0 NatLeFamily.casesType 0 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨casesPrior,reachesCases⟩,.tail _ (.head _),.head _,by decide,by decide,.inr ⟨rfl,rfl,rfl⟩,
    casesCovered,casesModel⟩

end VLean.TermAdmission.NatLeWitness
