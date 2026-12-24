import Proof.TermAdmission.NestedHistoryInstall
import Proof.Families.NestedRelaxedRoleSlots

/-! Eager reduction and natural primitive classes in a reachable environment
come from the corresponding names in its declaration history. -/

set_option autoImplicit false
namespace VLean.K.History
open Core Core.Admission Core.Families Core.Families.Nested TermAdmission

private theorem binaryName_at {n : Nat} (bound : n < 14) :
    binaryNames[n]? = some (primitiveName (n + 1)) := by
  simp [binaryNames, List.getElem?_range bound]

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
    have atIndex := binaryName_at lt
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

open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode recNames_of_step)

private theorem binaryName_idxOf {n : Nat} (bound : n < 14) :
    binaryNames.idxOf? (primitiveName (n + 1)) = some n := by
  have atN := binaryName_at bound
  obtain ⟨len, indexed⟩ := List.getElem?_eq_some_iff.mp atN
  have distinct : binaryNames.Nodup := by decide
  apply List.idxOf?_eq_some_iff.mpr
  refine ⟨len, indexed, fun j earlier same => ?_⟩
  have hj : j < binaryNames.length := Nat.lt_trans earlier len
  have eq : j = n := distinct.eq_of_getElem_eq hj len (same.trans indexed.symm)
  omega

private theorem pinName_protected {n : Nat} (bound : n < 15) :
    (if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)) ∈ Reserved.protectedNames := by
  by_cases succ : n = 14
  · subst n
    decide
  · have bin := List.mem_of_getElem? (binaryName_at (by omega : n < 14))
    simp only [ite_eq_right succ]
    exact List.mem_append_left _ bin

private def binaryFree (id : Reserved.FamilyIdentity) : Bool :=
  !binaryNames.contains id.former.1 && id.constructors.all (fun c => !binaryNames.contains c.1)

private theorem familyRecord_binaryFree {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id) : binaryFree id = true := by
  unfold Reserved.familyRecord at found
  dsimp only at found
  split at found <;> try split at found <;> try split at found <;> try split at found <;>
    try split at found <;> try split at found
  all_goals first
    | (obtain rfl := Option.some.inj found.symm; subst_vars; decide)
    | contradiction

private theorem generatedFamily_binaryFree {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.generatedFamilies.lookup name = some id) : binaryFree id = true := by
  have checked : Reserved.generatedFamilies.all (fun record => binaryFree record.2) = true := by decide
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.all_eq_true.mp checked (name, id) (eq ▸ List.mem_append_right l (.head r))

private theorem family_entry_not_binary {h : Reserved.History} {b : Block} {roles : Roles}
    {ann : Nat → Option Nat} {before after : Context} (step : FamilyStep roles ann before b after)
    (matched : Reserved.blockMatches h b = true) {e : Entry} (member : e ∈ b.entries) :
    e.constant.name ∉ binaryNames := by
  obtain ⟨m, id, only, identity, former, size, ctor⟩ := blockMatches_decode matched
  have noBinary : binaryFree id = true := identity.elim familyRecord_binaryFree generatedFamily_binaryFree
  simp only [binaryFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true] at noBinary
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap] at member
  rcases member with
    (⟨⟨m', j⟩, hm, rfl⟩ | ⟨⟨m', j⟩, hm, ⟨⟨c, k⟩, hc, rfl⟩⟩) | ⟨⟨m', j⟩, hm, rfl⟩
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    simpa only [former] using noBinary.1
  · have same : m' = m := by
      simpa [only] using List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    subst m'
    have get := List.mk_mem_zipIdx_iff_getElem?.mp hc
    have bound : k < id.constructors.length := size.symm ▸ (List.getElem?_eq_some_iff.mp get).1
    have named := ctor k c _ get (List.getElem?_eq_getElem bound)
    exact named ▸ noBinary.2 _ (List.getElem_mem bound)
  · have recName := recNames_of_step step m'
      (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm))
    change m'.recursor.name ∉ binaryNames
    rw [recName]
    have checked : binaryNames.all (fun
      | .str _ suffix => suffix != "rec"
      | _ => true) = true := by decide
    intro mem
    simpa using List.all_eq_true.mp checked _ mem

private theorem point_not_succ {prior : List Declaration} {d : Point}
    (auth : d.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) d = true)
    (named : d.name = ConLeche.natSuccName) : False := by
  have matched := auth (named ▸ (by decide : ConLeche.natSuccName ∈ Reserved.protectedNames))
  have notAuto : d.name ≠ Reserved.autoParamName := named ▸ (by decide : ConLeche.natSuccName ≠ _)
  have old := ReservedPointMatches.old_of_non_auto notAuto matched
  have absentRecord : Reserved.record ConLeche.natSuccName = none := by decide
  have absentPoint : Reserved.generatedPoints.lookup ConLeche.natSuccName = none := by
    simpa using FamilySoundness.NestedGeneratedRecords.generatedPoints_succ
  simp [Reserved.pointMatches, Reserved.generatedPointMatches, named, absentRecord, absentPoint] at old

private theorem fresh_ne_history_index {prior : List Declaration} {before : Context}
    (prev : Admits prior before) {i j : Nat} {name : ConLeche.Name}
    (old : (i, name) ∈ historyEntries prior) (fresh : Fresh before j) : i ≠ j := by
  rintro rfl
  obtain ⟨u, t, q, typed⟩ := (typeInHistory prev i).mpr ⟨name, old⟩
  exact fresh u t q typed

/-- At every published index, the reserved primitive name determines its class. -/
theorem natOpClass_of_mem_historyEntries {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i n : Nat} (bound : n < 15)
    (present : (i, if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)) ∈ historyEntries ds) :
    Γ.1.natOpClass i = n + 1 := by
  let name := if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)
  have protectedName : name ∈ Reserved.protectedNames := pinName_protected bound
  change (i, name) ∈ historyEntries ds at present
  induction ok with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    cases step with
    | admit fresh auth =>
      rcases List.mem_append.mp present with now | old
      · obtain ⟨same, named⟩ := Prod.mk.inj (List.mem_singleton.mp now)
        have bin : n ≠ 14 := by
          intro succ
          exact point_not_succ auth (by simpa [name, succ] using named.symm)
        have dName : d.name = primitiveName (n + 1) := by simpa [name, bin] using named.symm
        simp [publishPoint, publish, same, dName, binaryName_idxOf (by omega : n < 14)]
      · have off := fresh_ne_history_index prev old fresh
        simpa [publishPoint, publish, off] using ih old
  | @quotient prior before after d prev _ step ih =>
    cases step with
    | admit fresh =>
      rcases List.mem_append.mp present with now | old
      · have named : name = QuotientPackage.memberName d.part :=
          congrArg Prod.snd (List.mem_singleton.mp now)
        have excluded (part : QuotientPackage.Part) :
            QuotientPackage.memberName part ∉ binaryNames ∧
              QuotientPackage.memberName part ≠ ConLeche.natSuccName := by
          cases part <;> decide
        by_cases succ : n = 14
        · exact ((excluded d.part).2 (by simpa [name, succ] using named.symm)).elim
        · have inBinary := List.mem_of_getElem? (binaryName_at (by omega : n < 14))
          exact ((excluded d.part).1 (by simpa [← named, name, succ] using inBinary)).elim
      · have off := fresh_ne_history_index prev old fresh
        cases part : d.part <;> simpa [publishQuotient, part, publish, off] using ih old
  | @family prior before after b prev fresh names auth step ih =>
    rw [familyResult step]
    rcases List.mem_append.mp present with now | old
    · obtain ⟨e, mem, named⟩ := List.mem_map.mp now
      have atIndex : e.constant.index = i := congrArg Prod.fst named
      cases found : b.entries.find? (fun v => v.constant.index == i) with
      | none => exact (List.find?_eq_none.mp found e mem (beq_iff_eq.mpr atIndex)).elim
      | some v =>
        have vMem := List.mem_of_find?_eq_some found
        have vIndex : v.constant.index = i :=
          beq_iff_eq.mp (List.find?_some (p := fun (c : Entry) => c.constant.index == i) found)
        have same := Admits.family prev fresh names auth step
        have vEntry : (i, v.constant.name) ∈ historyEntries (.family b :: prior) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨v, vMem, Prod.ext vIndex rfl⟩)
        have vName := (inputNameAt same vEntry).symm.trans (inputNameAt same present)
        have matched := auth v vMem (vName ▸ protectedName)
        by_cases succ : n = 14
        · have atSucc : v.constant.name = ConLeche.natSuccName := by simpa [name, succ] using vName
          simp [published, withTypes, found, entryClass vMem, matched, atSucc, succ]
        · have inBinary := List.mem_of_getElem? (binaryName_at (by omega : n < 14))
          exact (family_entry_not_binary step matched vMem (by simpa [vName, name, succ] using inBinary)).elim
    · have off : b.entries.find? (fun e => e.constant.index == i) = none :=
        List.find?_eq_none.mpr fun e mem hit =>
          fresh_ne_history_index prev old (fresh e mem) (beq_iff_eq.mp hit).symm
      simpa [published, withTypes, off] using ih old
  | @nested prior before after p src w prev _ unprotected step ih =>
    rw [step.publication]
    rcases List.mem_append.mp present with now | old
    · obtain ⟨c, mem, named⟩ := List.mem_map.mp now
      have cName : c.name = name := congrArg Prod.snd named
      exact (unprotected c mem (cName ▸ protectedName)).elim
    · have off : ∀ c ∈ p.constants, i ≠ c.index :=
        fun c mem => fresh_ne_history_index prev old (nestedFresh step mem)
      have aux : p.auxiliary.find? (fun r => r.constant.index == i) = none :=
        List.find?_eq_none.mpr fun r mem hit =>
          off r.constant (List.mem_append_right _ (List.mem_map_of_mem mem)) (beq_iff_eq.mp hit).symm
      have original : p.original.entries.find? (fun e => e.constant.index == i) = none :=
        List.find?_eq_none.mpr fun e mem hit =>
          off e.constant (List.mem_append_left _ (List.mem_map_of_mem mem)) (beq_iff_eq.mp hit).symm
      simpa [PublicBlock.published, PublicBlock.auxTypes, published, withTypes, aux, original]
        using ih old

/-- Membership under `Nat.add` identifies primitive class 1. -/
theorem natAddClass_of_mem_historyEntries {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i : Nat} (present : (i, ConLeche.natAddName) ∈ historyEntries ds) :
    Γ.1.natOpClass i = 1 :=
  natOpClass_of_mem_historyEntries (n := 0) ok (by decide) present

end VLean.K.History
