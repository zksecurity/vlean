import Proof.Families.StoredEquation
import Proof.Families.GeneratedScope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission

/-- The recursor type is assembled from the former and constructor
telescopes. Its own constant is unnecessary to check that type. -/
theorem RecursorOpening.Checked.typeReferences {ann Γ b member roles K} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles)
    (former : Kept K member.former.type) (hasFormer : K member.former.index)
    (hasCtor : ∀ c ∈ member.ctors, Kept K c.type ∧ K c.index)
    (before : Locality.Closed Γ.1 Γ.2 K)
    (stageF : let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K) :
    Kept K member.recursor.type := by
  have params := (o.opened.references before (plainKept o.shift former) (by simp)).1
  have familyUse : Kept K r.majorType := appsKept hasFormer params
  have mot : Kept K r.motive := ⟨familyUse,trivial⟩
  have maj : Kept K r.major := familyUse
  have minors (x) (hx : x ∈ r.minors) : Kept K x := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
    have jlt : j < member.ctors.length := h.count ▸ (List.getElem?_eq_some_iff.mp hj).1
    let jFin : Fin member.ctors.length := ⟨j,jlt⟩
    obtain ⟨eq⟩ := h.equation jFin
    have hc := hasCtor _ (List.getElem_mem (n := j) jlt)
    have fields := (eq.opening.references stageF (plainKept eq.shift hc.1) (by simpa using params)).1
    have args : Kept K (apps (.const member.ctors[j].index (universes b.numUniverses b.large.toNat))
        (o.params ++ eq.fields)) := appsKept hc.2 fields
    have ed : x = .fvar eq.depth eq.minorType := Option.some.inj (hj.symm.trans eq.minor)
    rw [ed]
    change Kept K eq.minorType
    exact closePiKept eq.minorClose ⟨mot,args⟩ (fun x mem => fields x (List.mem_append_right _ mem))
  apply closePiKept h.close ⟨mot,maj⟩
  intro x mem
  rcases List.mem_append.mp mem with hp | only
  · rcases List.mem_append.mp hp with shared | rest
    · exact params x shared
    · rcases List.mem_cons.mp rest with rfl | minor
      · exact mot
      · exact minors x minor
  · obtain rfl := List.mem_singleton.mp only
    exact maj

end VLean.Core.Families
