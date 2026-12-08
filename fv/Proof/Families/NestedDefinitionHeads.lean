import Proof.TermAdmission.ReservedPointMatches
import Proof.Families.NestedSourceAvoid
import Proof.Families.NestedGeneratedRecords

/-!
# The target names of the source table's definitions

A definition or alias of the source table sits at a slot whose fixed `kind` column is `definition`.
Such a slot is published by an earlier point declaration with a definition body: the formers,
constructors and recursors of blocks and the quotient package never set `kind` to `definition`.
The internal name of a point's slot is either the point's own name, kept only when the point matches
a reserved wrapper record (`optParam`, `outParam`, `semiOutParam`, `eagerReduce`, `Quot.sound`), or
a numeral. Neither is a `Nat` operation nor `Nat.zero`. No fixed native name is consulted and the
`natOpClass` and `eliminator` columns are not needed.

* `kind_definition_origin`: a `definition` slot of an admitted context belongs to a point.
* `definition_name_safe`: the internal name of such a slot at a longer history is not a `Nat`
  operation and not `Nat.zero`.
* `source_definition_names`: every definition or alias entry of the source table has such a target
  name; `source_valueHeadSafe`: every definition stored in the source table's environment is
  renamed away from `Nat.zero` (and from every `Nat` operation).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedDefinitionHeads
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.CoreSoundness VLean.TermAdmission
open VLean.FamilySoundness.NestedSourceEnv VLean.FamilySoundness.NestedInertBridge
  VLean.FamilySoundness.NestedFormerNames VLean.FamilySoundness.NestedSourcesBridge
  VLean.Families.NestedLiteralWhnf

/-! ## The `definition` kind column -/

theorem kind_published {roles : Roles} {Γ : Context} {b : Block} {i : Nat}
    (h : (published roles Γ b).1.kind i = .definition) : Γ.1.kind i = .definition := by
  unfold published withTypes at h
  simp only at h
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [hf] at h; simpa using h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.getD_some] at h
    obtain ⟨j, hj⟩ : ∃ k, k = Entry.kind e := ⟨_, rfl⟩
    cases hp : e.position <;> simp [Entry.kind, hp] at h

theorem kind_nested {roles : Roles} {Γ : Context} {p : PublicBlock} {i : Nat}
    (h : (p.published Γ roles).1.kind i = .definition) : Γ.1.kind i = .definition := by
  unfold PublicBlock.published PublicBlock.auxTypes at h
  simp only at h
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none => rw [hf] at h; exact kind_published (by simpa using h)
  | some a => rw [hf] at h; simp at h

/-- **A `definition` slot of an admitted context belongs to a point declaration.** -/
theorem kind_definition_origin {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) {i : Nat}
    (hk : Γ.1.kind i = .definition) : ∃ p : Point, Declaration.point p ∈ ds ∧ p.index = i := by
  induction h with
  | empty => simp [Admission.empty] at hk
  | @point prior before after d _ _ step ih =>
    cases step
    by_cases hi : i = d.index
    · exact ⟨d, List.mem_cons_self .., hi.symm⟩
    · simp only [publishPoint, publish, hi, ↓reduceIte] at hk
      obtain ⟨q, mem, idx⟩ := ih hk
      exact ⟨q, List.mem_cons_of_mem _ mem, idx⟩
  | @quotient prior before after d _ _ step ih =>
    cases step
    by_cases hi : i = d.index
    · cases hp : d.part <;> simp [publishQuotient, publish, hi, hp] at hk
    · simp only [publishQuotient, publish, hi, ↓reduceIte] at hk
      obtain ⟨q, mem, idx⟩ := ih hk
      exact ⟨q, List.mem_cons_of_mem _ mem, idx⟩
  | @family prior before after b' _ _ _ _ step ih =>
    rw [familyResult step] at hk
    obtain ⟨q, mem, idx⟩ := ih (kind_published hk)
    exact ⟨q, List.mem_cons_of_mem _ mem, idx⟩
  | @nested prior before after p src w _ _ _ step ih =>
    rw [step.publication] at hk
    obtain ⟨q, mem, idx⟩ := ih (kind_nested (Γ := before) hk)
    exact ⟨q, List.mem_cons_of_mem _ mem, idx⟩

/-! ## The `natOpClass` column of a `definition` slot -/

theorem natOp_published {roles : Roles} {Γ : Context} {b : Block} {i : Nat}
    (h : (published roles Γ b).1.kind i = .definition) :
    (published roles Γ b).1.natOpClass i = Γ.1.natOpClass i := by
  have hk := h
  unfold published withTypes at h ⊢
  simp only at h ⊢
  cases hf : b.entries.find? (fun e => e.constant.index == i) with
  | none => simp
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.getD_some] at h
    cases hp : e.position <;> simp [Entry.kind, hp] at h

theorem natOp_nested {roles : Roles} {Γ : Context} {p : PublicBlock} {i : Nat}
    (h : (p.published Γ roles).1.kind i = .definition) :
    (p.published Γ roles).1.natOpClass i = Γ.1.natOpClass i := by
  have hΓ := kind_nested h
  unfold PublicBlock.published PublicBlock.auxTypes at h ⊢
  simp only at h ⊢
  cases hf : p.auxiliary.find? (fun r => r.constant.index == i) with
  | none =>
    rw [hf] at h
    simp only [Option.map_none, Option.getD_none] at h ⊢
    exact natOp_published h
  | some a => rw [hf] at h; simp at h

/-- **A `definition` slot's `natOpClass` is its point's published primitive class.** -/
theorem natOp_definition_origin {ds : List Declaration} {Γ : Context} (h : Admits ds Γ) {i : Nat}
    (hk : Γ.1.kind i = .definition) :
    ∃ p : Point, Declaration.point p ∈ ds ∧ p.index = i ∧
      Γ.1.natOpClass i = ((binaryNames.idxOf? p.name).map (· + 1)).getD 0 := by
  induction h with
  | empty => simp [Admission.empty] at hk
  | @point prior before after d _ _ step ih =>
    cases step
    by_cases hi : i = d.index
    · subst hi
      exact ⟨d, List.mem_cons_self .., rfl, by simp [publishPoint, publish]⟩
    · simp only [publishPoint, publish, hi, ↓reduceIte] at hk
      obtain ⟨q, mem, idx, nat⟩ := ih hk
      refine ⟨q, List.mem_cons_of_mem _ mem, idx, ?_⟩
      simpa [publishPoint, publish, hi] using nat
  | @quotient prior before after d _ _ step ih =>
    cases step
    by_cases hi : i = d.index
    · cases hp : d.part <;> simp [publishQuotient, publish, hi, hp] at hk
    · simp only [publishQuotient, publish, hi, ↓reduceIte] at hk
      obtain ⟨q, mem, idx, nat⟩ := ih hk
      refine ⟨q, List.mem_cons_of_mem _ mem, idx, ?_⟩
      simpa [publishQuotient, publish, hi] using nat
  | @family prior before after b' _ _ _ _ step ih =>
    rw [familyResult step] at hk ⊢
    obtain ⟨q, mem, idx, nat⟩ := ih (kind_published hk)
    exact ⟨q, List.mem_cons_of_mem _ mem, idx, (natOp_published hk).trans nat⟩
  | @nested prior before after p src w _ _ _ step ih =>
    rw [step.publication] at hk ⊢
    obtain ⟨q, mem, idx, nat⟩ := ih (kind_nested (Γ := before) hk)
    exact ⟨q, List.mem_cons_of_mem _ mem, idx, (natOp_nested (Γ := before) hk).trans nat⟩

/-! ## The internal names of a point's slot -/

theorem record_name_cases {name : ConLeche.Name} {d : ConLeche.Declaration}
    (h : Reserved.record name = some d) :
    name = ConLeche.Name.str .anonymous "optParam" ∨ name = ConLeche.Name.str .anonymous "outParam" ∨
      name = ConLeche.Name.str .anonymous "semiOutParam" ∨ name = ConLeche.eagerReduceName ∨
      name = ConLeche.quotSoundName := by
  unfold Reserved.record at h
  by_cases h1 : name = ConLeche.Name.str .anonymous "optParam"
  · exact Or.inl h1
  by_cases h2 : name = ConLeche.Name.str .anonymous "outParam"
  · exact Or.inr (Or.inl h2)
  by_cases h3 : name = ConLeche.Name.str .anonymous "semiOutParam"
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : name = ConLeche.eagerReduceName
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : name = ConLeche.quotSoundName
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  simp [h1, h2, h3, h4, h5] at h

theorem reserved_name_safe {name : ConLeche.Name}
    (h : name = ConLeche.Name.str .anonymous "optParam" ∨ name = ConLeche.Name.str .anonymous "outParam" ∨
      name = ConLeche.Name.str .anonymous "semiOutParam" ∨ name = ConLeche.eagerReduceName ∨
      name = ConLeche.quotSoundName) :
    ¬ NatOpName name ∧ name ≠ ConLeche.natZeroName := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
  · constructor
    · intro nat
      obtain ⟨t, e⟩ := natOpName_str nat
      simp [ConLeche.natName, ConLeche.eagerReduceName, ConLeche.quotSoundName, ConLeche.quotName] at e
    · simp [ConLeche.natZeroName, ConLeche.natName, ConLeche.eagerReduceName, ConLeche.quotSoundName, ConLeche.quotName]

/-- The `autoParam` slot's name is safe too. -/
theorem auto_name_safe : ¬ NatOpName ConLeche.autoParamName ∧ ConLeche.autoParamName ≠ ConLeche.natZeroName := by
  constructor
  · intro nat
    obtain ⟨t, e⟩ := natOpName_str nat
    simp [ConLeche.natName, ConLeche.autoParamName] at e
  · simp [ConLeche.natZeroName, ConLeche.natName, ConLeche.autoParamName]

/-- A `Nat` operation name is `Nat.succ` or one of the fourteen binary primitive names. -/
theorem natOp_cases {c : ConLeche.Name} (h : NatOpName c) :
    c = ConLeche.natSuccName ∨ binaryNames.idxOf? c ≠ none := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals exact Or.inr (by decide)

/-- **A generated point's name is safe** when its primitive class is zero: not a `Nat` operation
(the binary primitives have a nonzero class, `Nat.succ` is no generated point) and not `Nat.zero`. -/
theorem generated_name_safe {p : Point} {ty : ConLeche.ConstantVal → Bool} {h : Reserved.History}
    (matched : Reserved.generatedPointMatches p ty h = true)
    (nat : ((binaryNames.idxOf? p.name).map (· + 1)).getD 0 = 0) :
    ¬ NatOpName p.name ∧ p.name ≠ ConLeche.natZeroName := by
  have found : Reserved.generatedPoints.lookup p.name ≠ none := by
    intro none
    simp [Reserved.generatedPointMatches, none] at matched
  have idx : binaryNames.idxOf? p.name = none := by
    cases hi : binaryNames.idxOf? p.name with
    | none => rfl
    | some k => simp [hi] at nat
  refine ⟨fun hn => ?_, fun hz => ?_⟩
  · rcases natOp_cases hn with e | e
    · apply found
      have := VLean.FamilySoundness.NestedGeneratedRecords.generatedPoints_succ
      rw [e]; simpa using this
    · exact e idx
  · apply found
    have := VLean.FamilySoundness.NestedGeneratedRecords.generatedPoints_zero
    rw [hz]; simpa using this

/-- **A point's slot has a safe internal name**, for a point that is not a primitive: its published
primitive class is zero. -/
theorem point_name_safe {xs : List Declaration} {Γ₀ : Context} (full : Admits xs Γ₀)
    {p : Point} (mem : Declaration.point p ∈ xs) (base : ConLeche.Env)
    (nat : ((binaryNames.idxOf? p.name).map (· + 1)).getD 0 = 0) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant p.index) ∧
      (historyNames xs (base.consts.map (·.name))).constant p.index ≠ ConLeche.natZeroName := by
  obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp mem
  have suf : Declaration.point p :: t <:+ xs := ⟨s, eq.symm⟩
  have present : (p.index, p.name) ∈ (Declaration.point p).constants := by simp [Declaration.constants]
  rcases historyNameCases full suf present (fun q => by intro e; cases e) base with
    ⟨name, hit, -, eqn⟩ | ⟨j, eqn, -⟩
  · rw [eqn]
    simp only [canonical, Declaration.constants, List.lookup_cons_self] at hit
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hit
    obtain ⟨matched, rfl⟩ := hit
    rcases VLean.TermAdmission.ReservedPointMatches.cases_of_matches matched with matched | auto
    · cases hr : Reserved.record p.name with
      | some d' => exact reserved_name_safe (record_name_cases hr)
      | none =>
        unfold Reserved.pointMatches at matched
        simp only [hr] at matched
        exact generated_name_safe matched nat
    · rw [VLean.TermAdmission.ReservedPointMatches.auto_name auto]
      exact auto_name_safe
  · rw [eqn]
    exact ⟨not_natOp_num _ _, by simp [ConLeche.natZeroName, ConLeche.natName]⟩

/-- **A `definition` slot of the prior history has a safe internal name** at the full history, for a slot
whose `natOpClass` column is zero (the guard of every source definition and alias entry). -/
theorem definition_name_safe {xs prior : List Declaration} {Γ₀ Γ : Context} (full : Admits xs Γ₀)
    (suffix : prior <:+ xs) (previous : Admits prior Γ) (base : ConLeche.Env) {i : Nat}
    (hk : Γ.1.kind i = .definition) (nat : Γ.1.natOpClass i = 0) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant i) ∧
      (historyNames xs (base.consts.map (·.name))).constant i ≠ ConLeche.natZeroName := by
  obtain ⟨p, mem, rfl, column⟩ := natOp_definition_origin previous hk
  exact point_name_safe full (suffix.subset mem) base (column.symm.trans nat)

section Source
variable {xs prior : List Declaration} {Γ₀ before : Context} {groups : List SourceGroup}
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (src : PublicCheck.Sources before groups) (base : ConLeche.Env)

include full suffix previous in
/-- **Every definition or alias entry of the source table has a safe target name.** -/
theorem source_definition_names {e : PublicCheck.SourceEntry} (he : e ∈ src.entries)
    (isDef : (∃ i a t b, e = .definition i a t b) ∨ ∃ i t u, e = .alias i t u) :
    ¬ NatOpName ((historyNames xs (base.consts.map (·.name))).constant e.index) ∧
      (historyNames xs (base.consts.map (·.name))).constant e.index ≠ ConLeche.natZeroName := by
  have valid := (src.valid e he).2.2
  rcases isDef with ⟨i, a, t, b, rfl⟩ | ⟨i, t, u, rfl⟩
  · exact definition_name_safe full suffix previous base valid.2.1 valid.2.2.1
  · exact definition_name_safe full suffix previous base valid.1 valid.2.1

include full suffix previous in
/-- **Every definition stored in the source table's environment is renamed to a safe name**: not a
`Nat` operation and not `Nat.zero`, for any renaming sending the positional names to the internal
ones. -/
theorem source_valueHeadSafe (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) =
      (historyNames xs (base.consts.map (·.name))).constant i)
    {N : ConLeche.Name} {cv : ConLeche.ConstantVal} {v : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (h : src.environment.find? N = some (.defnInfo cv v hint)) :
    ¬ NatOpName (r N) ∧ r N ≠ ConLeche.natZeroName := by
  obtain ⟨e, he, same, rfl⟩ := env_find_entry src h
  rw [hr]
  apply source_definition_names full suffix previous src base he
  cases e with
  | typeOnly i a t => simp [PublicCheck.SourceEntry.record] at same
  | former g m => simp [PublicCheck.SourceEntry.record] at same
  | ctor g m c j nf => simp [PublicCheck.SourceEntry.record] at same
  | alias i t u => exact Or.inr ⟨i, t, u, rfl⟩
  | definition i a t b => exact Or.inl ⟨i, a, t, b, rfl⟩

end Source

end VLean.FamilySoundness.NestedDefinitionHeads
