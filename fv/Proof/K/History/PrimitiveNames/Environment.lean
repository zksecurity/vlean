import Proof.TermAdmission.NestedHistoryInstall

/-! Eager reduction and natural primitive classes in a reachable environment
come from the corresponding names in its declaration history. -/

set_option autoImplicit false
namespace VLean.K.History
open Core Core.Admission Core.Families Core.Families.Nested TermAdmission

private theorem pointClass_name {name : ConLeche.Name} {n : Nat}
    (classified : ((binaryNames.idxOf? name).map (· + 1)).getD 0 = n + 1) :
    n < 14 ∧ name = primitiveName (n + 1) := by
  cases found : binaryNames.idxOf? name with
  | none => simp [found] at classified
  | some k =>
    have same : k = n := by simpa [found] using classified
    subst k
    obtain ⟨bound, read, _⟩ := List.idxOf?_eq_some_iff.mp found
    have lt : n < 14 := by simpa [binaryNames] using bound
    have atIndex : binaryNames[n]? = some (primitiveName (n + 1)) := by
      simp only [binaryNames, List.getElem?_map, List.getElem?_range lt, Option.map_some]
    rw [List.getElem?_eq_getElem bound, read] at atIndex
    exact ⟨lt, Option.some.inj atIndex⟩

private def positionConstant (b : Block) : Position → Option Constant
  | .former i => b.members[i]?.map (·.former)
  | .ctor i j => do (← b.members[i]?).ctors[j]?.map (·.toConstant)
  | .recursor i => b.members[i]?.map (·.recursor)

private theorem positionConstant_entry {b : Block} {e : Entry} (member : e ∈ b.entries) :
    positionConstant b e.position = some e.constant := by
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap] at member
  rcases member with (⟨⟨m, i⟩, hm, rfl⟩ | ⟨⟨m, i⟩, hm, ⟨⟨c, j⟩, hc, rfl⟩⟩) | ⟨⟨m, i⟩, hm, rfl⟩
  · simp [positionConstant, List.mk_mem_zipIdx_iff_getElem?.mp hm]
  · simp [positionConstant, List.mk_mem_zipIdx_iff_getElem?.mp hm,
      List.mk_mem_zipIdx_iff_getElem?.mp hc]
  · simp [positionConstant, List.mk_mem_zipIdx_iff_getElem?.mp hm]

private theorem entryClass {h : Reserved.History} {b : Block} {e : Entry} (member : e ∈ b.entries) :
    ((Reserved.roles h b e.position).map (·.natOpClass)).getD 0 =
      if Reserved.blockMatches h b = true ∧ e.constant.name = ConLeche.natSuccName then 15 else 0 := by
  have located := positionConstant_entry member
  have protectedSucc : ConLeche.natSuccName ∈ Reserved.protectedNames := by decide
  cases pos : e.position
  case' former j =>
    simp only [positionConstant, pos] at located
    simp only [Reserved.roles, Option.bind_eq_bind, located, Option.bind_some]
  case' ctor j k =>
    cases atMember : b.members[j]?
    case none => simp [positionConstant, pos, atMember] at located
    case' some m =>
      simp only [positionConstant, pos, atMember, Option.bind_eq_bind, Option.bind_some] at located
      simp only [Reserved.roles, atMember, Option.bind_eq_bind, Option.bind_some, located]
  case' recursor j =>
    simp only [positionConstant, pos] at located
    simp only [Reserved.roles, Option.bind_eq_bind, located, Option.bind_some]
  all_goals
    by_cases matched : Reserved.blockMatches h b = true
    · by_cases succ : e.constant.name = ConLeche.natSuccName
      · simp [matched, succ, protectedSucc]
      · by_cases guarded : e.constant.name ∈ Reserved.protectedNames <;> simp [matched, succ, guarded]
    · simp [Bool.eq_false_iff.mpr matched]

/-- Any eager reduction slot in an admitted environment was published under the wrapper's name. -/
theorem eagerReduce_mem_historyEntries {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i : Nat} (eager : Γ.1.eagerReduce i = true) :
    (i, ConLeche.eagerReduceName) ∈ historyEntries ds := by
  induction ok with
  | empty => contradiction
  | @point prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · have named : d.name = ConLeche.eagerReduceName := by
        simpa [publishPoint, publish, same] using eager
      exact List.mem_append_left _ (List.mem_singleton.mpr (Prod.ext same named.symm))
    · exact List.mem_append_right _ (ih (by simpa [publishPoint, publish, same] using eager))
  | @quotient prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · cases part : d.part <;> simp [publishQuotient, part, publish, same] at eager
    · cases part : d.part <;>
        exact List.mem_append_right _ (ih (by simpa [publishQuotient, part, publish, same] using eager))
  | @family prior before after b _ _ _ _ step ih =>
    rw [familyResult step] at eager
    cases found : b.entries.find? (fun e => e.constant.index == i) with
    | none => exact List.mem_append_right _ (ih (by simpa [published, withTypes, found] using eager))
    | some e => simp [published, withTypes, found] at eager
  | @nested prior before after p src w _ _ _ step ih =>
    rw [step.publication] at eager
    cases aux : p.auxiliary.find? (fun r => r.constant.index == i) <;>
      cases found : p.original.entries.find? (fun e => e.constant.index == i) <;>
      simp [PublicBlock.published, PublicBlock.auxTypes, published, withTypes, aux, found] at eager
    exact List.mem_append_right _ (ih eager)

/-- A positive primitive class was published under its reserved name.
Point declarations provide classes 1–14, and a matched family provides class 15. -/
theorem natOpClass_mem_historyEntries {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i n : Nat} (classified : Γ.1.natOpClass i = n + 1) :
    n < 15 ∧ (i, if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)) ∈ historyEntries ds := by
  induction ok with
  | empty => contradiction
  | @point prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · obtain ⟨lt, named⟩ := pointClass_name (by simpa [publishPoint, publish, same] using classified)
      have ne : n ≠ 14 := by omega
      refine ⟨by omega, List.mem_append_left _ ?_⟩
      exact List.mem_singleton.mpr (Prod.ext same (by simpa [ne] using named.symm))
    · obtain ⟨bound, mem⟩ := ih (by simpa [publishPoint, publish, same] using classified)
      exact ⟨bound, List.mem_append_right _ mem⟩
  | @quotient prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · cases part : d.part <;> simp [publishQuotient, part, publish, same] at classified
    · have old : before.1.natOpClass i = n + 1 := by
        cases part : d.part <;> simpa [publishQuotient, part, publish, same] using classified
      exact (ih old).imp_right (List.mem_append_right _)
  | @family prior before after b _ _ _ _ step ih =>
    rw [familyResult step] at classified
    cases found : b.entries.find? (fun e => e.constant.index == i) with
    | none =>
      exact (ih (by simpa [published, withTypes, found] using classified)).imp_right
        (List.mem_append_right _)
    | some e =>
      have mem := List.mem_of_find?_eq_some found
      have atIndex : e.constant.index = i := beq_iff_eq.mp (List.find?_some (p := fun (c : Entry) => c.constant.index == i) found)
      have role : ((Reserved.roles (canonical prior) b e.position).map (·.natOpClass)).getD 0 = n + 1 := by
        simpa [published, withTypes, found] using classified
      rw [entryClass mem] at role
      split at role
      · rename_i matched
        have same : n = 14 := by omega
        subst n
        exact ⟨by decide, List.mem_append_left _ (List.mem_map.mpr
          ⟨e, mem, Prod.ext atIndex matched.2⟩)⟩
      · omega
  | @nested prior before after p src w _ _ unprotected step ih =>
    rw [step.publication] at classified
    cases aux : p.auxiliary.find? (fun r => r.constant.index == i) with
    | some r => simp [PublicBlock.published, PublicBlock.auxTypes, aux] at classified
    | none =>
      cases found : p.original.entries.find? (fun e => e.constant.index == i) with
      | none =>
        exact (ih (by simpa [PublicBlock.published, PublicBlock.auxTypes, published, withTypes,
          aux, found] using classified)).imp_right (List.mem_append_right _)
      | some e =>
        have role := rolesNone_of_unprotected (h := canonical prior) unprotected e
          (List.mem_of_find?_eq_some found)
        simp [PublicBlock.published, PublicBlock.auxTypes, published, withTypes, aux, found, role]
          at classified

end VLean.K.History
