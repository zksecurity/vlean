import Proof.Families.Equality
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families
open Core.Families.Example

private abbrev indexedBlock := Equality.exampleBlock false
private abbrev indexedMember := Equality.exampleMember false

private theorem notProtected (e : Entry) (mem : e ∈ indexedBlock.entries) :
    e.constant.name ∉ Reserved.protectedNames := by
  change e ∈ [_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

theorem indexedFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.numIndices = 1 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      AxiomHypothesis V h.declarations ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let roles := Reserved.roles (canonical [])
  have reaches : Admits [.family indexedBlock] (published roles empty indexedBlock) :=
    .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames])
      (fun e he pin => (notProtected e he pin).elim)
      (Equality.exampleAdmission false roles (Reserved.annotations (canonical [])) empty)
  have covered : ∀ d ∈ [.family indexedBlock], Covered d := by
    intro d mem
    obtain rfl : d = .family indexedBlock := List.mem_singleton.mp mem
    exact .inl notProtected
  have ax : AxiomHypothesis V [.family indexedBlock] :=
    noAxioms_hypothesis V (by intro p any; cases List.mem_singleton.mp any)
  refine ⟨_,⟨_,reaches⟩,indexedBlock,indexedMember,rfl,rfl,rfl,covered,ax,?_⟩
  apply SmallBasis.publicModel_of_familyReads V ⟨_,reaches⟩ covered ax
  intro _ _ _ _ b _ suffix _ _ _ certificate
  have mem : Declaration.family b ∈ [.family indexedBlock] := suffix.subset (.head _)
  obtain rfl := Declaration.family.inj (List.mem_singleton.mp mem)
  rcases certificate with ⟨_,rec⟩ | ⟨_,mu⟩
  · have impossible : false = true := rec.recursive
    exact Bool.noConfusion impossible
  · have impossible : 1 < 1 := mu.several
    exact (Nat.lt_irrefl _ impossible).elim

end VLean.TermAdmission
