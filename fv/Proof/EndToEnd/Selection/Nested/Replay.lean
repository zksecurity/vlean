import Proof.EndToEnd.Selection.Nested.Certificate
import Proof.EndToEnd.Selection.Packages

/-! Recover the certificate at the step which admitted a nested declaration.
Its original prefix and the selected history both project from the full
history, even if they were assembled in different orders. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck (RelaxedCertificate)
open K.History (Admitted Assignment)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Δ Ξ : Context} {p : PublicBlock}

theorem nested_cut (ok : Admits ds Ξ) (mem : Declaration.nested p ∈ ds) :
    ∃ prior Γ after, ∃ src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior), ∃ w,
      List.IsSuffix prior ds ∧ Admits prior Γ ∧
      (∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) ∧
      RelaxedCertificate (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
        (sourceGroups prior) Γ p src w after := by
  induction ok with
  | empty => contradiction
  | @nested prior before after p' src w prev _ free cert ih =>
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      exact ⟨_,_,_,src,w,List.suffix_cons _ _,prev,free,cert⟩
    obtain ⟨_,_,_,s,t,inc,admitted,names,proof⟩ := ih old
    exact ⟨_,_,_,s,t,inc.trans (List.suffix_cons _ _),admitted,names,proof⟩
  | point _ _ _ ih | quotient _ _ _ ih | family _ _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with eq | old
    · contradiction
    obtain ⟨_,_,_,s,t,inc,admitted,names,proof⟩ := ih old
    exact ⟨_,_,_,s,t,inc.trans (List.suffix_cons _ _),admitted,names,proof⟩

theorem replay_of_safe (env : SelectionSetup key params log ids)
    (full : Admitted ids log ds Ξ) (selected : Selection ds kept Δ)
    (mem : Declaration.nested p ∈ ds) (fresh : ∀ c ∈ p.constants, Fresh Δ c.index)
    (terms : BlockTerms (HasType Δ) p)
    (types : ∀ c ∈ p.constants, Literal.Safe Δ.1 c.type)
    (rules : ∀ r ∈ p.recursors, ∀ k ∈ r.rules, Literal.Safe Δ.1 k.rhs) :
    ∃ Θ, Selection ds (.nested p :: kept) Θ := by
  obtain ⟨prior,Γ,_,src,w,inc,valid,free,cert⟩ := nested_cut full.reaches mem
  have proj : K.Projection ds prior := fun d h => ⟨_,inc.subset h,.same d⟩
  have old := proj.admitted full env.rules.retain valid
  obtain ⟨dst,step⟩ := transfer_certificate env old full selected inc free cert fresh terms
    (block_fits terms types rules)
  refine ⟨_,extend_package selected mem (fun _ => by simp)
    (.nested selected.admitted (newNames selected full mem ?_) free step)⟩
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  exact fresh k hk

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.nested_cut
#print axioms VLean.EndToEnd.Selection.Nested.replay_of_safe
