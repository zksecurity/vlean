import Proof.Families.MutualFrame
import Proof.Families.MutualCallReadout
import Proof.Families.GeneratedScope
import Proof.Families.SharedFormerReplay

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model

/-- The hypothesis type of a mutual call uses its target motive and
field data, without reading any recursor constant. -/
theorem MutualCallInfo.hypothesisKept {ann Γ b params prefixVars motives depth K}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    (closed : Locality.Closed Γ.1 Γ.2 K) (domain : Kept K info.domain)
    (field : Kept K info.field) (motive : Kept K info.motive) : Kept K info.hypothesis := by
  obtain ⟨args,_,cursor⟩ := info.view.opens.references closed domain (by simp)
  have terminal : Kept K info.terminal := by
    rcases info.view.reduces with eq | red
    · exact eq ▸ cursor
    · exact (Locality.replayFull true closed (A := K) (fun _ => id) red cursor).1
  rw [info.target] at terminal
  have indices := fun a (ha : a ∈ info.indices) =>
    ((Locality.foldKept _ _).mp terminal).2 a (List.mem_append_right _ ha)
  change Kept K info.hypothesisType
  exact closePiKept info.hypothesisShape ⟨appsKept motive indices,appsKept field args⟩ args

/-- Every mutual recursor type uses only earlier constants, all block
formers, and all constructors. Generated recursive calls occur only in
the equations, which are checked after every recursor type is staged. -/
theorem MutualFamily.typeReferences {roles ann Γ b L K} (family : MutualFamily roles ann Γ b L)
    (formers : ∀ m ∈ b.members, Kept K m.former.type ∧ K m.former.index)
    (constructors : ∀ m ∈ b.members, ∀ c ∈ m.ctors, Kept K c.type ∧ K c.index)
    (stageF : let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K)
    (i : Fin b.members.length) : Kept K b.members[i].recursor.type := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have params : ∀ x ∈ L.params, Kept K x := by
    have check := (family.memberAt first).former
    have opening : Opens ann (withTypes Γ b roles b.formers) false 0 (family.memberLayout first).shifted
        (L.params ++ (family.memberLayout first).indices)
        ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
        (family.memberLayout first).terminal := by simpa [first] using check.telescope
    have refs := (opening.references stageF (plainKept check.shift
      (formers _ (List.getElem_mem first.isLt)).1) (by simp)).1
    exact fun x mem => refs x (List.mem_append_left _ mem)
  have binders (k : Fin b.members.length) : ∀ x ∈ L.params ++ (family.memberLayout k).indices, Kept K x := by
    have check := (family.memberAt k).former
    have previous : ∀ x ∈ (L.params ++ (family.memberLayout k).indices).take
        (if k.val = 0 then 0 else L.params.length), Kept K x := by
      split
      · simp
      · simpa only [List.take_append_length] using params
    exact (check.telescope.references stageF (plainKept check.shift
      (formers _ (List.getElem_mem k.isLt)).1) previous).1
  have major (k : Fin b.members.length) : Kept K
      (apps (recursiveFamily b b.members[k]) (L.params ++ (family.memberLayout k).indices)) :=
    appsKept (formers _ (List.getElem_mem k.isLt)).2 (binders k)
  have motive (k : Fin b.members.length) : Kept K (family.memberLayout k).motive := by
    change Kept K (family.memberLayout k).motiveType
    exact closePiKept (family.memberAt k).recursor.motiveShape ⟨major k,trivial⟩
      (fun x mem => binders k x (List.mem_append_right _ mem))
  have motives : ∀ x ∈ L.motives, Kept K x := by
    intro x mem
    obtain ⟨ml,mlmem,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,hit⟩ := List.getElem?_of_mem mlmem
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have lt : k < b.members.length := by rwa [family.memberCount] at bound
    exact motive ⟨k,lt⟩
  have minors : ∀ x ∈ L.minors, Kept K x := by
    intro x mem
    obtain ⟨ml,mlmem,minorMem⟩ := List.mem_flatMap.mp mem
    obtain ⟨cl,clmem,rfl⟩ := List.mem_map.mp minorMem
    obtain ⟨k,mlAt⟩ := List.getElem?_of_mem mlmem
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp mlAt
    have lt : k < b.members.length := by rwa [family.memberCount] at bound
    let memberIndex : Fin b.members.length := ⟨k,lt⟩
    obtain ⟨j,clAt⟩ := List.getElem?_of_mem clmem
    obtain ⟨ctorBound,rfl⟩ := List.getElem?_eq_some_iff.mp clAt
    have ctorLt : j < b.members[memberIndex].ctors.length := by
      change j < (family.memberLayout memberIndex).ctors.length at ctorBound
      rwa [(family.memberAt memberIndex).ctorCount] at ctorBound
    let ctorIndex : Fin b.members[memberIndex].ctors.length := ⟨j,ctorLt⟩
    let layout := family.constructorLayout memberIndex ctorIndex
    have check := family.constructorAt memberIndex ctorIndex
    change Kept K layout.minor
    have prev := constructors _ (List.getElem_mem memberIndex.isLt) _ (List.getElem_mem ctorIndex.isLt)
    obtain ⟨vars,domains,target⟩ := check.opening.telescope.references stageF
      (plainKept check.opening.shift prev.1) (by simpa only [List.take_append_length] using params)
    have reaches : ∀ a ∈ layout.resultIndices, Kept K a := fun a ha =>
      ((Locality.foldKept _ _).mp target).2 a (List.mem_append_right _ ha)
    obtain ⟨infos,hypsEq,_,_,aligned⟩ := check.fold.callReadout
    have hyps : ∀ h ∈ layout.hyps, Kept K h := by
      rw [← hypsEq]
      intro h mem
      obtain ⟨info,inInfos,rfl⟩ := List.mem_map.mp mem
      obtain ⟨fieldAt,domainAt,_⟩ := aligned info inInfos
      exact info.hypothesisKept stageF
        (domains _ (List.mem_append_right _ (List.mem_of_getElem? domainAt)))
        (vars _ (List.mem_append_right _ (List.mem_of_getElem? fieldAt)))
        (motives _ (List.mem_of_getElem? info.motiveAt))
    change Kept K layout.minorType
    refine closePiKept check.minor.typeShape
      ⟨appsKept (motive memberIndex) reaches,appsKept prev.2 vars⟩ ?_
    intro a ha
    rcases List.mem_append.mp ha with field | hyp
    · exact vars _ (List.mem_append_right _ field)
    · exact hyps _ hyp
  apply closePiKept (family.memberAt i).recursor.typeShape
    ⟨appsKept (motive i) (fun x mem => binders i x (List.mem_append_right _ mem)),major i⟩
  intro x mem
  rcases List.mem_append.mp mem with before | last
  · rcases List.mem_append.mp before with front | index
    · rw [L.prefixVars_eq] at front
      rcases List.mem_append.mp front with param | rest
      · exact params x param
      · exact (List.mem_append.mp rest).elim (motives x) (minors x)
    · exact binders i x (List.mem_append_right _ index)
  · obtain rfl := List.mem_singleton.mp last; exact major i

end VLean.Core.Families
