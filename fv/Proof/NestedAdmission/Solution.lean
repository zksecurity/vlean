import Proof.Families.NestedRoseRawAdmission
import Proof.TermAdmission.PublicSoundnessBridge

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested

open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      Admits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by
  refine ⟨RawAdmission.after,listBlock,RawAdmission.reaches,rfl,?_,?_,RawAdmission.auxNilItem,?_,
    RawAdmission.auxNilReduces⟩
  · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
  · exact .inr ⟨_,.head _,_,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩


theorem nestedRosePublicCertificate :
    ∃ (list : Block) (before after : Context)
      (src : PublicCheck.Sources before (sourceGroups [.family list]))
      (w : PublicCheck.RelaxedWitness),
      Admits [.family list] before ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      NewNames [.family list] (.nested block) ∧
      (∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames) ∧
      PublicCheck.RelaxedCertificate (Reserved.roles (canonical [.family list]))
        (Reserved.annotations (canonical [.family list])) (sourceGroups [.family list])
        before block src w after := by
  refine ⟨listBlock,userBefore,_,roseSources,rw,
    UserListElimination.reachesFamily,rfl,?_,?_,rose_certificate_extension⟩
  · intro c hc d hd prev hp
    obtain rfl := List.mem_singleton.mp hd
    change c ∈ [_,_,_,_] at hc
    change prev ∈ [_,_,_,_] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc hp
    rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl <;> decide
  · decide

private theorem nestedUnprotectedOfAdmits {xs : List Declaration} {Γ : Context}
    (h : Admits xs Γ) : ∀ p, Declaration.nested p ∈ xs →
      ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames := by
  induction h with
  | empty => intro p hp; cases hp
  | point _ _ _ ih | quotient _ _ _ ih =>
    intro p hp
    exact ih p ((List.mem_cons.mp hp).resolve_left (by intro eq; cases eq))
  | family _ _ _ _ _ ih =>
    intro p hp
    exact ih p ((List.mem_cons.mp hp).resolve_left (by intro eq; cases eq))
  | nested _ _ unprotected _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with eq | old
    · obtain rfl := Declaration.nested.inj eq
      exact unprotected
    · exact ih p old

theorem nestedNatRejected (xs : List Declaration) (Γ : Context) (p : PublicBlock)
    (admitted : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (named : ∃ c ∈ p.constants, c.name = ConLeche.natName) : False := by
  obtain ⟨c, hc, name⟩ := named
  exact nestedUnprotectedOfAdmits admitted p seen c hc (by rw [name]; decide)

theorem nestedRoseCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block),
      let xs : List Declaration := [.nested block,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by
  let xs : List Declaration := [.nested block,.family listBlock]
  have coverage : ∀ d ∈ xs, Covered d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact VLean.FamilySoundness.NestedRawChain.rose_unprotected
    · obtain rfl := List.mem_singleton.mp hd
      exact .inl (by decide)
  have standard : StandardAxiomsOnly xs := by
    intro later p prior eq _
    have mem : Declaration.point p ∈ xs := by
      rw [eq]
      exact List.mem_append_right _ (.head _)
    simp [xs] at mem
  exact ⟨RawAdmission.after,listBlock,RawAdmission.reaches,coverage,standard,rfl,
    soundnessStandard V RawAdmission.after ⟨xs,RawAdmission.reaches⟩ coverage standard⟩

end VLean.TermAdmission
