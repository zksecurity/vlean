/- The class prefix over the canonical Nat block: outParam at 81, Mul at 82 to 84, Mul.mul at 85,
HMul at 87 to 89, HMul.hMul at 90 and instHMul at 91. The Nat instance `instMulNat` at 86 is a
generic step over the slot of a Nat.mul built elsewhere. -/
import Proof.TermAdmission.NatWitnessHMul
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission.NatClassWitness
open Core Core.Admission Core.Families
open NatAddWitness
open NatWitnessOutParam (opPoint)

abbrev opPrior : List Declaration := .point opPoint :: natPrior
abbrev opContext : Context := publishPoint natContext opPoint
abbrev mulClassPrior : List Declaration := .family NatWitnessMul.block :: opPrior
abbrev mulClassContext : Context := published (Reserved.roles (canonical opPrior)) opContext NatWitnessMul.block
abbrev mulProjPrior : List Declaration := .point NatWitnessMul.projPoint :: mulClassPrior
abbrev mulProjContext : Context := publishPoint mulClassContext NatWitnessMul.projPoint
abbrev hmClassPrior : List Declaration := .family NatWitnessHMul.block :: mulProjPrior
abbrev hmClassContext : Context := published (Reserved.roles (canonical mulProjPrior)) mulProjContext NatWitnessHMul.block
abbrev hmProjPrior : List Declaration := .point NatWitnessHMul.projPoint :: hmClassPrior
abbrev hmProjContext : Context := publishPoint hmClassContext NatWitnessHMul.projPoint
abbrev hmInstPrior : List Declaration := .point NatWitnessHMul.instPoint :: hmProjPrior
abbrev hmInstContext : Context := publishPoint hmProjContext NatWitnessHMul.instPoint

theorem opMatched : Reserved.pointMatches (canonical natPrior) opPoint = true := by decide

theorem reachesOp : Admits opPrior opContext :=
  .point reachesNat (freshName (by decide))
    (NatWitnessOutParam.step (freshIndex reachesNat (by decide)) (fun _ => opMatched))


theorem mulEntries : NatWitnessMul.block.entries =
    [⟨NatWitnessMul.member.former,.former 0,1⟩,⟨NatWitnessMul.ctor.toConstant,.ctor 0 0,1⟩,
     ⟨NatWitnessMul.member.recursor,.recursor 0,2⟩] := rfl

theorem mulAuthenticated : Reserved.blockMatches (canonical opPrior) NatWitnessMul.block = true := by decide

theorem reachesMulClass : Admits mulClassPrior mulClassContext := by
  refine .family reachesOp ?_ ?_ (fun _ _ _ => mulAuthenticated) (NatWitnessMul.familyStep _ _)
  · intro e mem
    rw [mulEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesOp (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    rw [mulEntries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

theorem mulSlots : NatWitnessMul.Slots mulClassContext := NatWitnessMul.publishedSlots _ _

theorem mulProjMatched : Reserved.pointMatches (canonical mulClassPrior) NatWitnessMul.projPoint = true := by decide

theorem reachesMulProj : Admits mulProjPrior mulProjContext :=
  .point reachesMulClass (freshName (by decide))
    (NatWitnessMul.projStep mulSlots (freshIndex reachesMulClass (by decide)) (fun _ => mulProjMatched))

theorem hmEntries : NatWitnessHMul.block.entries =
    [⟨NatWitnessHMul.member.former,.former 0,3⟩,⟨NatWitnessHMul.ctor.toConstant,.ctor 0 0,3⟩,
     ⟨NatWitnessHMul.member.recursor,.recursor 0,4⟩] := rfl

theorem hmAuthenticated : Reserved.blockMatches (canonical mulProjPrior) NatWitnessHMul.block = true := by decide

theorem opAtMulClass : NatWitnessOutParam.Slots mulClassContext :=
  let s := NatWitnessOutParam.publishedSlots natContext
  ⟨.inl s.type,s.value,s.cls,s.elim⟩

theorem opAtMulProj : NatWitnessOutParam.Slots mulProjContext :=
  opAtMulClass.point (p := NatWitnessMul.projPoint) (by decide)

theorem hmAnnotation : Reserved.annotations (canonical mulProjPrior) 81 = some 1 := by decide

theorem reachesHmClass : Admits hmClassPrior hmClassContext := by
  refine .family reachesMulProj ?_ ?_ (fun _ _ _ => hmAuthenticated)
    (NatWitnessHMul.familyStep _ _ opAtMulProj hmAnnotation)
  · intro e mem
    rw [hmEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesMulProj (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    rw [hmEntries] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

theorem hmSlots : NatWitnessHMul.Slots hmClassContext := NatWitnessHMul.publishedSlots _ _

theorem hmProjMatched : Reserved.pointMatches (canonical hmClassPrior) NatWitnessHMul.projPoint = true := by decide

theorem opAtHmClass : NatWitnessOutParam.Slots hmClassContext :=
  let s := opAtMulProj
  ⟨.inl s.type,s.value,s.cls,s.elim⟩

theorem reachesHmProj : Admits hmProjPrior hmProjContext :=
  .point reachesHmClass (freshName (by decide))
    (NatWitnessHMul.projStep opAtHmClass hmSlots (freshIndex reachesHmClass (by decide)) (fun _ => hmProjMatched))


theorem hmInstMatched : Reserved.pointMatches (canonical hmProjPrior) NatWitnessHMul.instPoint = true := by decide

theorem hmInstSlots : NatWitnessHMul.InstSlots hmProjContext := by
  refine ⟨hmSlots.point (p := NatWitnessHMul.projPoint) (by decide),
    opAtHmClass.point (p := NatWitnessHMul.projPoint) (by decide),?_,?_⟩
  · iterate 3 refine Or.inl ?_
    exact mulSlots.former
  · iterate 2 refine Or.inl ?_
    exact .inr ⟨rfl,rfl,rfl⟩

theorem reachesHmInst : Admits hmInstPrior hmInstContext :=
  .point reachesHmProj (freshName (by decide))
    (NatWitnessHMul.instStep hmInstSlots (freshIndex reachesHmProj (by decide)) (fun _ => hmInstMatched))

theorem classCovered : ∀ d ∈ hmInstPrior, Covered d := by
  intro d mem
  simp only [hmInstPrior,hmProjPrior,hmClassPrior,mulProjPrior,mulClassPrior,opPrior,natPrior,
    List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro h; exact ((by decide : NatWitnessHMul.instPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessHMul.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [hmEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro h; exact ((by decide : NatWitnessMul.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [mulEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro _; decide
  · exact .inr (.inr ⟨rfl,Example.Natural.member,.head _,.inl rfl⟩)


theorem classModel {V : Type _} [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate hmInstPrior)) := by
  have ax : AxiomHypothesis V hmInstPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [hmInstPrior,hmProjPrior,hmClassPrior,mulProjPrior,mulClassPrior,opPrior,natPrior,
      List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq <;> cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V hmInstContext ⟨hmInstPrior,reachesHmInst⟩ classCovered ax

/-- The Mul and HMul classes with `outParam`, their projections and `instHMul`, over the canonical
Nat block, with a model. `instMulNat` is a generic step over any Nat.mul slot. -/
theorem reservedClassWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      canonical h.declarations 81 = some NatWitnessOutParam.opName ∧
      canonical h.declarations 82 = some NatWitnessMul.key ∧
      canonical h.declarations 85 = some NatWitnessMul.projName ∧
      canonical h.declarations 87 = some NatWitnessHMul.key ∧
      canonical h.declarations 90 = some NatWitnessHMul.projName ∧
      canonical h.declarations 91 = some NatWitnessHMul.instName ∧
      Γ.1.constType 91 1 NatWitnessHMul.instType 0 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨hmInstPrior,reachesHmInst⟩,by decide,by decide,by decide,by decide,by decide,by decide,
    .inr ⟨rfl,rfl,rfl⟩,classCovered,classModel⟩

end VLean.TermAdmission.NatClassWitness
