import Proof.Families.RecursiveBranchesCrest
import Proof.Families.RecursiveCallTransfer

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open Locality

def recursiveSupport (E : ConLeche.Env) (names : Names) (former : Nat) (c : Nat) : Prop :=
  (E.find? (names.constant c)).isSome = true ∨ c = former

/-- The former stage can read the earlier declarations and the former
itself. Every opened constructor and recursive-field view stays there. -/
theorem RecursiveFrame.supportClosed {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fc : Closed b.numUniverses member.former.type)
    (n : Names) {E : ConLeche.Env} (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    let K := recursiveSupport E n member.former.index
    let F := withTypes Γ b roles b.formers
    Locality.Closed F.1 F.2 K ∧ (∀ c, HasType F c → K c) ∧
      Kept K member.former.type ∧ ∀ x ∈ o.params, Kept K x := by
  intro K F
  have present (i : Nat) (h : HasType Γ i) : (E.find? (n.constant i)).isSome = true := by
    obtain ⟨ar,T,q,hit⟩ := h
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ hit
    exact Option.isSome_iff_exists.mpr ⟨ci,found⟩
  obtain ⟨u,T,check,_⟩ := family.formed
  have keptFormer : Kept K member.former.type :=
    closedCheckKept (fun c h => Or.inl (present c h)) check fc.1
  have one : b.formers = [⟨member.former,.former 0,b.numUniverses⟩] := by simp [Block.formers,family.single]
  have cl : Locality.Closed F.1 F.2 K := by
    apply stageClosed owners closure present (fun _ h => Or.inl h) ?_ ordinary
      (fun e h => List.mem_append_left _ (List.mem_append_left _ h))
    intro e mem key
    rw [one,List.mem_singleton] at mem
    subst e
    exact keptFormer
  have typed (c : Nat) (h : HasType F c) : K c := by
    obtain ⟨ar,T,q,hit⟩ := h
    rcases hit with old | ⟨entry,atEntry,rfl,_,_⟩
    · exact Or.inl (present c ⟨ar,T,q,old⟩)
    · rw [one,List.mem_singleton] at atEntry
      subst entry
      exact Or.inr rfl
  refine ⟨cl,typed,keptFormer,?_⟩
  have parameters := o.former.telescope.parameterReferences cl (plainKept o.former.shift keptFormer)
  exact fun x mem => parameters x (List.mem_append_left _ mem)

/-- The hypothesis and call readings use the earlier model on all
constants that their block-free argument domains and indices read. -/
theorem RecursiveBranchReadout.transfer {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j) (family : RecursiveMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    {E : ConLeche.Env} (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    {V : Type _} [ConLeche.SetTheory V] (M N : ConLeche.Name → List Nat → V)
    (agree : AgreeOn E M N) (literals : ∀ c ∈ ConLeche.litGuardNames, M c = N c)
    (φ : ConLeche.Name → Nat) :
    ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ idx τ, eval M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
        eval N φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) := by
  obtain ⟨cl,typed,_,parameters⟩ := o.supportClosed family fc n ag owners closure ordinary
  obtain ⟨u,T,check,_⟩ := branch.certificate.formed
  have ctorKept := closedCheckKept typed check cc.1
  have shifted := plainKept branch.readout.shift ctorKept
  intro info mem
  have alignment := branch.aligned info mem
  have domain := info.domainKept branch.readout.toRecursiveOpening alignment.2.1 cl shifted parameters
  apply info.transfer cl domain n M N ?_ literals φ
  intro c key different
  rcases key with old | same
  · exact agree _ old
  · exact False.elim (different same)

end VLean.Core.Families
