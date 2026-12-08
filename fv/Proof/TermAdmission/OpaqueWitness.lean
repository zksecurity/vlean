/- An opaque declaration with a body, admitted from the empty context: `opaque propType : Sort 1 :=
Prop`. Its translated record is its type alone (con-leche reads an opaque declaration as an axiom
record), and the one-declaration history has a model. -/
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.Families.ExampleTyping

set_option autoImplicit false
namespace VLean.TermAdmission.OpaqueWitness
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)

def opaquePoint : Point := ⟨0,.str .anonymous "propType",0,.sort (.succ .zero),.opaqueDecl (.sort .zero)⟩

abbrev after : Context := publishPoint empty opaquePoint

private theorem fresh : Fresh empty 0 := by
  intro n t q h
  exact h.elim

private theorem step : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks []) (canonical []) p = true)
    empty opaquePoint after :=
  .admit fresh (fun h => absurd h (by decide)) ⟨rfl,rfl,by decide⟩ (.succ (.succ .zero))
    ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨⟨rfl,rfl,by decide⟩,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩)
    (fun _ bad => by cases bad)

def run : Admitted after :=
  ⟨[.point opaquePoint],.point .empty (by unfold NewNames; decide) step⟩

private theorem covered : ∀ d ∈ run.declarations, Covered d := by
  intro d mem
  change d ∈ [Declaration.point opaquePoint] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  subst mem
  exact fun h => absurd h (by decide)

private theorem standard : StandardAxiomsOnly run.declarations := by
  intro later p prior hs isAxiom
  have mem : Declaration.point p ∈ run.declarations := hs ▸ List.mem_append_right _ (.head _)
  change Declaration.point p ∈ [Declaration.point opaquePoint] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  obtain rfl := Declaration.point.inj mem
  cases isAxiom

/-- An opaque declaration with a body is admitted; its translated record is its type and the
history has a model. -/
theorem opaqueWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (o : Point),
      h.declarations = [.point o] ∧ o.value = .opaqueDecl (.sort .zero) ∧ o.type = .sort (.succ .zero) ∧
      (.axiomInfo ⟨o.name,[],.sort (.succ .zero)⟩ : ConLeche.ConstantInfo) ∈
        ConLeche.constantsOf (translate h.declarations) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨after,run,opaquePoint,rfl,rfl,rfl,List.mem_of_getElem? (i := 0) rfl,
    coveredSoundnessStandard V after run covered standard⟩

end VLean.TermAdmission.OpaqueWitness
