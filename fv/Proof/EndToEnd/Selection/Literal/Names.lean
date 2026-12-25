import Proof.K.History.PublishedPins
import Proof.TermAdmission.ReservedColumns

/-! The literal pins of an admitted context name entries of its history.

`slotPins_of_history` reads the columns at a named entry. Here a column gives
back the entry. A set pin comes from a declaration of the history, and only a
declaration with the pinned name sets it. The string rule reads no pin for
`Nat`. That name comes from the type in the reserved record of `Char.ofNat`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Core Core.Admission Core.Families Core.Families.Nested TermAdmission

variable {kept : List Declaration} {Δ : Context} {i : Nat}

/-- A role exists only in a block that matches its reserved record. -/
private theorem matched_of_role {h : Reserved.History} {b : Core.Families.Block} {pos : Position}
    {r : ReservedRole} (hit : Reserved.roles h b pos = some r) :
    Reserved.blockMatches h b = true := by
  cases matched : Reserved.blockMatches h b with
  | true => rfl
  | false => cases pos <;> simp [Reserved.roles, matched] at hit

/-- The pins of a role are those of the name of its entry. -/
private theorem role_pin {h : Reserved.History} {b : Core.Families.Block} {e : Entry} (mem : e ∈ b.entries)
    {r : ReservedRole} (hit : Reserved.roles h b e.position = some r) :
    StagePin e.constant.name r :=
  SmallBasis.rolesSupportedByName (n := ⟨fun _ => e.constant.name, fun _ => .anonymous⟩)
    mem (matched_of_role hit) rfl r hit

/-- The pins of a published block come from its own entries or from the context before it. -/
private theorem family_pin {h : Reserved.History} {before : Context} {b : Core.Families.Block} :
    ((published (Reserved.roles h) before b).1.natAddress i = true →
      before.1.natAddress i = true ∨
        ∃ e ∈ b.entries, e.constant.index = i ∧ e.constant.name = ConLeche.natName) ∧
    ∀ p, (published (Reserved.roles h) before b).1.stringAddress i = some p →
      before.1.stringAddress i = some p ∨
        ∃ e ∈ b.entries, e.constant.index = i ∧ e.constant.name = stringName p := by
  cases found : b.entries.find? (fun e => e.constant.index == i) with
  | none =>
    simp only [published, withTypes, found, Option.map_none, Option.getD_none]
    exact ⟨.inl, fun _ => .inl⟩
  | some e =>
    have mem := List.mem_of_find?_eq_some found
    have index : e.constant.index = i :=
      beq_iff_eq.mp (List.find?_some (p := fun c : Entry => c.constant.index == i) found)
    simp only [published, withTypes, found, Option.map_some, Option.getD_some]
    cases role : Reserved.roles h b e.position with
    | none => simp
    | some r =>
      have pin := role_pin mem role
      exact ⟨fun hit => .inr ⟨e, mem, index, pin.natFormer hit⟩,
        fun p hit => .inr ⟨e, mem, index, pin.stringPin p hit⟩⟩

/-- Every literal pin of an admitted context names an entry of its history. -/
theorem pins_in_history (ok : Admits kept Δ) :
    (Δ.1.natAddress i = true → (i, ConLeche.natName) ∈ historyEntries kept) ∧
      ∀ p, Δ.1.stringAddress i = some p → (i, stringName p) ∈ historyEntries kept := by
  induction ok with
  | empty => constructor <;> intros <;> contradiction
  | @point prior before after d prev _ step ih =>
    cases step
    refine ⟨fun hit => List.mem_append_right _ (ih.1 hit), fun p hit => ?_⟩
    by_cases at_ : i = d.index
    · refine List.mem_append_left _ (List.mem_singleton.mpr (Prod.ext at_ ?_))
      simp only [publishPoint, publish, at_, ite_true] at hit
      split at hit
      · cases hit; exact Eq.symm ‹_›
      · split at hit
        · cases hit; exact Eq.symm ‹_›
        · contradiction
    · exact List.mem_append_right _ (ih.2 p (by simpa [publishPoint, publish, at_] using hit))
  | @quotient prior before after d prev _ step ih =>
    cases step
    refine ⟨fun hit => List.mem_append_right _ (ih.1 hit), fun p hit => ?_⟩
    by_cases at_ : i = d.index
    · simp [publishQuotient, publish, at_] at hit
    · exact List.mem_append_right _ (ih.2 p (by simpa [publishQuotient, publish, at_] using hit))
  | @family prior before after b prev _ _ _ step ih =>
    rw [familyResult step]
    have entry {n : ConLeche.Name} : (∃ e ∈ b.entries, e.constant.index = i ∧ e.constant.name = n) →
        (i, n) ∈ historyEntries (.family b :: prior) := fun ⟨e, mem, index, name⟩ =>
      List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, Prod.ext index name⟩)
    exact ⟨fun hit => (family_pin.1 hit).elim (fun old => List.mem_append_right _ (ih.1 old)) entry,
      fun p hit => (family_pin.2 p hit).elim (fun old => List.mem_append_right _ (ih.2 p old)) entry⟩
  | @nested prior before after q src w prev _ _ step ih =>
    rw [step.publication]
    have entry {n : ConLeche.Name} :
        (∃ e ∈ q.original.entries, e.constant.index = i ∧ e.constant.name = n) →
        (i, n) ∈ historyEntries (.nested q :: prior) := fun ⟨e, mem, index, name⟩ =>
      List.mem_append_left _ (List.mem_map.mpr
        ⟨e.constant, List.mem_append_left _ (List.mem_map_of_mem mem), Prod.ext index name⟩)
    cases aux : q.auxiliary.find? (fun r => r.constant.index == i) with
    | some r => simp [PublicBlock.published, PublicBlock.auxTypes, aux]
    | none =>
      simp only [PublicBlock.published, PublicBlock.auxTypes, aux, Option.map_none, Option.getD_none]
      exact ⟨fun hit => (family_pin.1 hit).elim (fun old => List.mem_append_right _ (ih.1 old)) entry,
        fun p hit => (family_pin.2 p hit).elim (fun old => List.mem_append_right _ (ih.2 p old)) entry⟩

/-- A constant of a record is a constant of the term that matches it. -/
private theorem const_of_term {h : Reserved.History} {ps : List ConLeche.Name} {e : VLean.Expr}
    {n : ConLeche.Name} {us : List ConLeche.Level} (named : n ≠ .anonymous)
    (eq : Reserved.namedTerm h ps e = .const n us) : ∃ c, h c = some n := by
  cases e <;> simp only [Reserved.namedTerm, CoreSoundness.term, ConLeche.Expr.const.injEq,
    reduceCtorEq] at eq
  rename_i c _
  refine ⟨c, ?_⟩
  cases hit : h c with
  | none => simp [hit] at eq; exact (named eq.1.symm).elim
  | some m => simpa [hit] using eq.1

private theorem charOfNat_record : ∃ cv rhs,
    Reserved.generatedPoints.lookup ConLeche.charOfNatName = some (.definitionRecord cv rhs) ∧
      cv.type = .forallE (.const ConLeche.natName []) (.const ConLeche.charName []) :=
  ⟨_, _, rfl, rfl⟩

/-- The reserved type of `Char.ofNat` refers to authentic `Nat` and `Char` entries. -/
private theorem charOfNat_type {h : Reserved.History} {d : Point}
    (name : d.name = ConLeche.charOfNatName) (matched : Reserved.pointMatches h d = true) :
    (∃ c, h c = some ConLeche.natName) ∧ ∃ c, h c = some ConLeche.charName := by
  obtain ⟨cv, rhs, found, type⟩ := charOfNat_record
  have absent : Reserved.record ConLeche.charOfNatName = none := by decide
  have same : Reserved.namedTerm h cv.levelParams d.type = cv.type := by
    cases value : d.value <;>
      simp [Reserved.pointMatches, Reserved.generatedPointMatches, name, absent, found, value,
        Reserved.matchesType] at matched
    exact matched.1.2
  rw [type] at same
  cases shape : d.type <;> simp only [shape, Reserved.namedTerm, CoreSoundness.term,
    ConLeche.Expr.forallE.injEq, reduceCtorEq] at same
  exact ⟨const_of_term (by decide) same.1, const_of_term (by decide) same.2⟩

/-- A history that declares `Char.ofNat` declares `Nat` and `Char`. -/
theorem nat_char_of_charOfNat (ok : Admits kept Δ)
    (present : (i, ConLeche.charOfNatName) ∈ historyEntries kept) :
    (∃ j, (j, ConLeche.natName) ∈ historyEntries kept) ∧
      ∃ j, (j, ConLeche.charName) ∈ historyEntries kept := by
  have prot : ConLeche.charOfNatName ∈ Reserved.protectedNames := by decide
  have later {d : Declaration} {prior : List Declaration}
      (old : (∃ j, (j, ConLeche.natName) ∈ historyEntries prior) ∧
        ∃ j, (j, ConLeche.charName) ∈ historyEntries prior) :
      (∃ j, (j, ConLeche.natName) ∈ historyEntries (d :: prior)) ∧
        ∃ j, (j, ConLeche.charName) ∈ historyEntries (d :: prior) :=
    old.imp (.imp fun _ => List.mem_append_right _) (.imp fun _ => List.mem_append_right _)
  induction ok with
  | empty => contradiction
  | @point prior before after d _ _ step ih =>
    rcases List.mem_append.mp present with now | old
    · have name : d.name = ConLeche.charOfNatName :=
        (congrArg Prod.snd (List.mem_singleton.mp now)).symm
      cases step with
      | admit _ auth =>
        have types := charOfNat_type name (ReservedPointMatches.old_of_non_auto
          (by rw [name]; decide) (auth (name ▸ prot)))
        exact later (types.imp (.imp fun _ => canonicalEntry) (.imp fun _ => canonicalEntry))
    · exact later (ih old)
  | @quotient prior before after d _ _ _ ih =>
    rcases List.mem_append.mp present with now | old
    · have ne (p : QuotientPackage.Part) : ConLeche.charOfNatName ≠ QuotientPackage.memberName p := by
        cases p <;> decide
      exact (ne d.part (congrArg Prod.snd (List.mem_singleton.mp now))).elim
    · exact later (ih old)
  | @family prior before after b _ _ _ auth step ih =>
    rcases List.mem_append.mp present with now | old
    · obtain ⟨e, mem, eq⟩ := List.mem_map.mp now
      have name : e.constant.name = ConLeche.charOfNatName := congrArg Prod.snd eq
      exact (K.History.PublishedPins.family_name_exclusion step (auth e mem (name ▸ prot)) mem
        (name ▸ by decide)).elim
    · exact later (ih old)
  | @nested prior before after q src w _ _ unprotected _ ih =>
    rcases List.mem_append.mp present with now | old
    · obtain ⟨c, mem, eq⟩ := List.mem_map.mp now
      have name : c.name = ConLeche.charOfNatName := congrArg Prod.snd eq
      exact (unprotected c mem (name ▸ prot)).elim
    · exact later (ih old)

/-- A `Nat` pin locates `Nat` in the history. The pin alone already implies a published type. -/
theorem nat_history (ok : Admits kept Δ) (pin : Δ.1.natAddress i = true) (_typed : HasType Δ i) :
    (i, ConLeche.natName) ∈ historyEntries kept :=
  (pins_in_history ok).1 pin

/-- The premises of the string rule locate every name that a string literal needs. -/
theorem string_history (ok : Admits kept Δ) (pin : Δ.1.stringAddress i = some .stringType)
    (_typed : HasType Δ i) (slots : Core.StringSlots Δ.1) :
    ∀ n ∈ [ConLeche.stringName, ConLeche.stringOfListName, ConLeche.listNilName,
      ConLeche.listConsName, ConLeche.charName, ConLeche.charOfNatName, ConLeche.natName],
      ∃ j, (j, n) ∈ historyEntries kept := by
  have slot {p : StringPin} {arity : Nat} (h : StringSlot Δ.1 p arity) :
      ∃ j, (j, stringName p) ∈ historyEntries kept :=
    let ⟨c, _, address, _⟩ := h
    ⟨c, (pins_in_history ok).2 p address⟩
  obtain ⟨_, ofList, nil, cons, ofNat⟩ := slots
  obtain ⟨nat, char⟩ := nat_char_of_charOfNat ok (slot ofNat).choose_spec
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨i, (pins_in_history ok).2 _ pin⟩, slot ofList, slot nil, slot cons, char, slot ofNat, nat⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.nat_history
#print axioms VLean.EndToEnd.Selection.string_history
