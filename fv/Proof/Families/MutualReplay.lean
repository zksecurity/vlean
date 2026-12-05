import Proof.Families.MutualFrame
import Proof.Families.SharedFormerReplay
import Proof.Families.FormerDomainBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model

/-- The shared parameters' annotations come from the first former's fresh
opening, so all of their references already exist before the block. -/
theorem MutualFamily.parametersKept {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    ∀ x ∈ L.params, Kept (fun i => (E.find? (n.constant i)).isSome = true) x := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let ml := family.memberLayout first
  have check := (family.memberAt first).former
  have opening : Opens ann (withTypes Γ b roles b.formers) false 0 ml.shifted
      (L.params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal := by
    simpa [first] using check.telescope
  have mem := List.getElem_mem first.isLt
  obtain ⟨op,_,_⟩ := replayFormerOpening fixed (closed _ mem) (family.formed _ mem)
    model ag owners scope fresh ordinary check.shift opening check.resultSort
  have refs : Kept (fun i => (E.find? (n.constant i)).isSome = true) b.members[first].former.type := by
    obtain ⟨_,_,ck,_⟩ := family.formed _ mem
    exact resolvedNames n _ id (closedCheckResolves model ag.environment ck (closed _ mem).1)
  have all := (op.references scope (plainKept check.shift refs) (by simp)).1
  exact fun x hx => all x (List.mem_append_left _ hx)

/-- Every former can be replayed before the block, including shared
parameter annotations chosen by the first member. The added index-domain
sort checks replay at the same time. -/
theorem MutualFamily.replay {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length) :
    let ml := family.memberLayout i
    Opens ann Γ false (if i.val = 0 then 0 else L.params.length) ml.shifted
      (L.params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal ∧
    Reduces Γ ml.terminal (.sort ml.result) ∧
    ∃ grade : Level, ∀ a ∈ ml.indexDomains, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ := by
  intro ml
  have check := (family.memberAt i).former
  have params := family.parametersKept fixed closed model ag owners scope fresh ordinary
  have previous : ∀ x ∈ (L.params ++ ml.indices).take (if i.val = 0 then 0 else L.params.length),
      Kept (fun k => (E.find? (n.constant k)).isSome = true) x := by
    split
    · simp
    · simpa only [List.take_left] using params
  obtain ⟨opening,sort,typing⟩ := replayFormerOpeningShared fixed
    (closed _ (List.getElem_mem i.isLt)) (family.formed _ (List.getElem_mem i.isLt))
    model ag owners scope fresh ordinary check.shift check.telescope previous check.resultSort
  refine ⟨opening,sort,combineDomainBounds ?_⟩
  intro a mem
  obtain ⟨u,h⟩ := check.indexDomainSorts a mem
  exact ⟨u,typing a (List.mem_append_right _ mem) u h⟩

end VLean.Core.Families
