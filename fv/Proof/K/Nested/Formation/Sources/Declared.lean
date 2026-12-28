import Proof.Families.NestedPublicContextFold
import Proof.Families.NestedSourcesBridge

/-! What an admitted history declares at each index. Every index has one
declaration, one type and at most one value, and a family member of the
history publishes its constructor links. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Sources
open Core Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck TermAdmission
open FamilySoundness.NestedSourceEnv (Origin quotArity entry_cases former_entry ctor_entry familyTypes)
open FamilySoundness.NestedPublicContextFold (declFacts foldFacts familyFacts blockFacts nestedFacts admits_inv)
open FamilySoundness.NestedSourcesBridge (nodup_map_inj)
open FamilySoundness.NestedPublicSourceCertificate (Fact)

variable {ds : List Declaration} {Γ : Context}

/-- The index, arity and type of every constant of a declaration. -/
def declared : Declaration → List (Nat × Nat × Expr)
  | .point p => [(p.index, p.universes, p.type)]
  | .quotient q => [(q.index, quotArity q.part, QuotientPackage.template q.eqIndex q.former q.ctor q.part)]
  | .family b => b.entries.map fun e => (e.constant.index, e.universes, e.constant.type)
  | .nested p => p.original.entries.map (fun e => (e.constant.index, e.universes, e.constant.type)) ++
      p.auxiliary.map fun a =>
        (a.constant.index, p.original.numUniverses + p.original.large.toNat, a.constant.type)

theorem declared_indices (d : Declaration) :
    (declared d).map Prod.fst = d.constants.map Prod.fst := by
  cases d <;> simp [declared, Declaration.constants, PublicBlock.constants, Function.comp_def]

theorem history_indices (ds : List Declaration) :
    (ds.flatMap declared).map Prod.fst = (historyEntries ds).map Prod.fst := by
  simp only [historyEntries, List.map_flatMap, declared_indices]

/-- The published types are exactly the declared ones, at every rank. -/
theorem typed_iff (h : Admits ds Γ) (i u : Nat) (t : Expr) (q : Nat) :
    Γ.1.constType i u t q ↔ (i, u, t) ∈ ds.flatMap declared := by
  induction h with
  | empty => exact ⟨fun no => no.elim, fun no => by simp at no⟩
  | point _ _ step ih =>
    cases step
    simp only [publishPoint, publish, List.flatMap_cons, List.mem_append, declared, List.mem_singleton,
      Prod.mk.injEq, ih, or_comm]
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨j, part, e, f, mk⟩
    cases part <;>
      simp only [publishQuotient, publish, List.flatMap_cons, List.mem_append, declared,
        List.mem_singleton, Prod.mk.injEq, ih, or_comm, quotArity]
  | family _ _ _ _ step ih =>
    rw [familyResult step]
    simp only [published, withTypes, List.flatMap_cons, List.mem_append, declared, List.mem_map,
      Prod.mk.injEq, ih, or_comm]
  | nested _ _ _ step ih =>
    rw [step.publication, FamilySoundness.NestedPublicLookups.published_constType]
    simp only [List.flatMap_cons, List.mem_append, declared, List.mem_map, Prod.mk.injEq, ih, or_comm,
      eq_comm (a := u), eq_comm (a := t)]

theorem declared_nodup (h : Admits ds Γ) : ((ds.flatMap declared).map Prod.fst).Nodup := by
  rw [history_indices]
  exact indicesDistinct h

/-- An index has one arity and one type. -/
theorem type_unique (h : Admits ds Γ) {i u u' : Nat} {t t' : Expr} {q q' : Nat}
    (one : Γ.1.constType i u t q) (two : Γ.1.constType i u' t' q') : u = u' ∧ t = t' := by
  have eq := nodup_map_inj _ (declared_nodup h) ((typed_iff h _ _ _ _).mp one)
    ((typed_iff h _ _ _ _).mp two) rfl
  exact ⟨congrArg (·.2.1) eq, congrArg (·.2.2) eq⟩

/-- Published types are closed at their arity. -/
theorem type_syntax (h : Admits ds Γ) :
    ∀ {i u : Nat} {t : Expr} {q : Nat}, Γ.1.constType i u t q → Syntax u t := by
  suffices all : ∀ x ∈ ds.flatMap declared, Syntax x.2.1 x.2.2 from
    fun {_ _ _ _} typed => all _ ((typed_iff h _ _ _ _).mp typed)
  induction h with
  | empty => intro x no; simp at no
  | point _ _ step ih =>
    cases step with
    | admit _ _ closed =>
      intro x mem
      rcases List.mem_append.mp mem with new | old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨closed.2.1, closed.1, closed.2.2⟩
      · exact ih x old
  | @quotient _ _ _ d _ _ step ih =>
    intro x mem
    rcases List.mem_append.mp mem with new | old
    · obtain rfl := List.mem_singleton.mp new
      rcases d with ⟨j, part, e, f, mk⟩
      cases part <;> simp [Syntax, QuotientPackage.template, QuotientPackage.TemplateSyntax.bindCarrierAndRelation,
        QuotientPackage.TemplateSyntax.carrierSort, QuotientPackage.TemplateSyntax.eliminatorSort,
        QuotientPackage.TemplateSyntax.relation, QuotientPackage.TemplateSyntax.product,
        QuotientPackage.TemplateSyntax.prop, QuotientPackage.TemplateSyntax.boundVar,
        QuotientPackage.TemplateSyntax.applyTerm, QuotientPackage.TemplateSyntax.quotientAt,
        QuotientPackage.TemplateSyntax.respects, quotArity, exprLpb, lpb, Expr.fvb, Expr.lbr]
    · exact ih x old
  | family _ _ _ _ step ih =>
    intro x mem
    rcases List.mem_append.mp mem with new | old
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp new
      have closed := familyTypes step e he
      exact ⟨closed.2.1, closed.1, closed.2.2⟩
    · exact ih x old
  | nested _ _ _ step ih =>
    intro x mem
    rcases List.mem_append.mp mem with new | old
    · rcases List.mem_append.mp new with own | aux
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp own
        exact FamilySoundness.NestedRelaxedBounds.entrySyntax step he
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp aux
        exact (step.bounds.2 a (List.mem_append_right _ ha)).1
    · exact ih x old

/-- A published value is the body of an earlier definition. -/
theorem value_origin (h : Admits ds Γ) {i : Nat} {v : Expr} {q : Nat} (value : Γ.1.constValue i v q) :
    ∃ p, Declaration.point p ∈ ds ∧ p.index = i ∧ p.value = .definition v := by
  induction h with
  | empty => exact value.elim
  | @point _ _ _ d _ _ step ih =>
    cases step
    rcases value with old | ⟨rfl, body⟩
    · obtain ⟨p, mem, rest⟩ := ih old
      exact ⟨p, List.mem_cons_of_mem _ mem, rest⟩
    · refine ⟨d, List.mem_cons_self .., rfl, ?_⟩
      cases kind : d.value <;> simp_all [PointValue.published?]
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    have old := by
      rcases d with ⟨j, part, e, f, mk⟩
      cases part <;> exact ih (value.elim id fun no => nomatch no.2)
    obtain ⟨p, mem, rest⟩ := old
    exact ⟨p, List.mem_cons_of_mem _ mem, rest⟩
  | family _ _ _ _ step ih =>
    rw [familyResult step] at value
    obtain ⟨p, mem, rest⟩ := ih value
    exact ⟨p, List.mem_cons_of_mem _ mem, rest⟩
  | nested _ _ _ step ih =>
    rw [step.publication] at value
    obtain ⟨p, mem, rest⟩ := ih value
    exact ⟨p, List.mem_cons_of_mem _ mem, rest⟩

private theorem of_nodup_flatMap {A B : Type} {f : A → List B} : ∀ {l : List A}, (l.flatMap f).Nodup →
    ∀ a ∈ l, (f a).Nodup ∧ ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b
  | [], _, _, mem => nomatch mem
  | head :: tail, nodup, a, ha => by
    rw [List.flatMap_cons, List.nodup_append] at nodup
    obtain ⟨first, rest, apart⟩ := nodup
    rcases List.mem_cons.mp ha with rfl | later
    · refine ⟨first, fun b hb x inA inB => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact absurd rfl (apart x inA x (List.mem_flatMap.mpr ⟨b, hb, inB⟩))
    · refine ⟨(of_nodup_flatMap rest a later).1, fun b hb x inA inB => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl (apart x inB x (List.mem_flatMap.mpr ⟨a, later, inA⟩))
      · exact (of_nodup_flatMap rest a later).2 b hb x inA inB

private theorem declarations_nodup (h : Admits ds Γ) :
    (ds.flatMap fun d => d.constants.map Prod.fst).Nodup := by
  have distinct := indicesDistinct h
  rwa [historyEntries, List.map_flatMap] at distinct

/-- An index belongs to one declaration. -/
theorem declaration_unique (h : Admits ds Γ) {a b : Declaration} (ha : a ∈ ds) (hb : b ∈ ds) {i : Nat}
    (inA : i ∈ a.constants.map Prod.fst) (inB : i ∈ b.constants.map Prod.fst) : a = b :=
  (of_nodup_flatMap (declarations_nodup h) a ha).2 b hb i inA inB

/-- An index has one value. -/
theorem value_unique (h : Admits ds Γ) {i : Nat} {v v' : Expr} {q q' : Nat}
    (one : Γ.1.constValue i v q) (two : Γ.1.constValue i v' q') : v = v' := by
  obtain ⟨p, mem, at_, body⟩ := value_origin h one
  obtain ⟨p', mem', at', body'⟩ := value_origin h two
  have eq := declaration_unique h mem mem' (i := i) (by simp [Declaration.constants, at_])
    (by simp [Declaration.constants, at'])
  cases eq
  rw [body] at body'
  exact PointValue.definition.inj body'

/-! ### Family members -/

private theorem origin_declaration {b : Block} (o : Origin ds b) :
    ∃ d ∈ ds, (∀ e ∈ b.entries, e.constant.index ∈ d.constants.map Prod.fst) ∧
      (∀ p, d ≠ .point p) ∧ ∀ b', (d = .family b' ∨ ∃ p, d = .nested p ∧ p.original = b') → b' = b := by
  rcases o with mem | ⟨p, mem, rfl⟩
  · refine ⟨_, mem, ?_, nofun, ?_⟩
    · intro e he
      simp only [Declaration.constants, List.map_map]
      exact List.mem_map_of_mem he
    · rintro b' (eq | ⟨p, eq, -⟩)
      · cases eq; rfl
      · cases eq
  · refine ⟨_, mem, ?_, nofun, ?_⟩
    · intro e he
      simp only [Declaration.constants, PublicBlock.constants, List.map_append, List.map_map]
      exact List.mem_append_left _ (List.mem_map_of_mem he)
    · rintro b' (eq | ⟨p', eq, rfl⟩)
      · cases eq
      · cases eq; rfl

/-- An index of a block determines the block and the entry. -/
theorem entry_unique (h : Admits ds Γ) {b b' : Block} (o : Origin ds b) (o' : Origin ds b')
    {e e' : Entry} (he : e ∈ b.entries) (he' : e' ∈ b'.entries)
    (same : e.constant.index = e'.constant.index) : b = b' ∧ e = e' := by
  obtain ⟨d, mem, has, _, own⟩ := origin_declaration o
  obtain ⟨d', mem', has', _, _⟩ := origin_declaration o'
  obtain rfl := declaration_unique h mem mem' (has e he) (same ▸ has' e' he')
  obtain rfl : b' = b := by
    rcases o' with fam | ⟨p, nested, rfl⟩
    · refine own b' (.inl ?_)
      exact declaration_unique h mem fam (has e he) (by
        simp only [Declaration.constants, List.map_map]
        exact same ▸ List.mem_map_of_mem (f := fun e : Entry => e.constant.index) he')
    · refine own p.original (.inr ⟨p, ?_, rfl⟩)
      exact declaration_unique h mem nested (has e he) (by
        simp only [Declaration.constants, PublicBlock.constants, List.map_append, List.map_map]
        exact List.mem_append_left _
          (same ▸ List.mem_map_of_mem (f := fun e : Entry => e.constant.index) he'))
  refine ⟨rfl, ?_⟩
  have nodup : (b'.entries.map (·.constant.index)).Nodup := by
    have all := (of_nodup_flatMap (declarations_nodup h) d mem).1
    rcases o with fam | ⟨p, nested, rfl⟩
    · obtain rfl := declaration_unique h mem fam (has e he) (by
        simp only [Declaration.constants, List.map_map]
        exact List.mem_map_of_mem (f := fun e : Entry => e.constant.index) he)
      simpa only [Declaration.constants, List.map_map, Function.comp_def] using all
    · obtain rfl := declaration_unique h mem nested (has e he) (by
        simp only [Declaration.constants, PublicBlock.constants, List.map_append, List.map_map]
        exact List.mem_append_left _
          (List.mem_map_of_mem (f := fun e : Entry => e.constant.index) he))
      simp only [Declaration.constants, PublicBlock.constants, List.map_append, List.map_map,
        Function.comp_def] at all
      exact (List.nodup_append.mp all).1
  exact nodup_map_inj _ nodup he he' same

/-- A family entry has no published value. -/
theorem entry_valueless (h : Admits ds Γ) {b : Block} (o : Origin ds b) {e : Entry} (he : e ∈ b.entries)
    {v : Expr} {q : Nat} : ¬Γ.1.constValue e.constant.index v q := by
  intro value
  obtain ⟨p, mem, index, _⟩ := value_origin h value
  obtain ⟨d, inside, has, other, _⟩ := origin_declaration o
  exact other p (declaration_unique h inside mem (has e he) (by simp [Declaration.constants, index]))

private theorem listed {d : Declaration} (mem : d ∈ ds) : ∃ roles, declFacts roles d ⊆ foldFacts ds := by
  induction ds with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨_, fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨roles, sub⟩ := ih earlier
      exact ⟨roles, fun _ h => List.mem_append_right _ (sub h)⟩

private theorem block_published (h : Admits ds Γ) {b : Block} (o : Origin ds b) :
    ∀ f ∈ blockFacts b, f.holds Γ := by
  intro f hf
  refine (admits_inv h).1 f ?_
  rcases o with fam | ⟨p, nested, rfl⟩
  · obtain ⟨roles, sub⟩ := listed fam
    exact sub (List.mem_append_right _ hf)
  · obtain ⟨roles, sub⟩ := listed nested
    exact sub (List.mem_append_right _ (List.mem_append_right _ hf))

/-- The family data of a member of the history. -/
theorem former_published (h : Admits ds Γ) {b : Block} (o : Origin ds b) {m : Families.Member}
    (hm : m ∈ b.members) :
    Γ.2.indData m.former.index b.numParams m.numIndices m.ctors.length b.recursive.toNat :=
  block_published h o (.indData ..) (List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_self ..⟩)

/-- The constructor link and data of a member of the history. -/
theorem ctor_published (h : Admits ds Γ) {b : Block} (o : Origin ds b) {m : Families.Member}
    (hm : m ∈ b.members) {j : Nat} {c : Constructor} (at_ : m.ctors[j]? = some c) :
    Γ.2.ctorOf c.index m.former.index j ∧ Γ.2.ctorData c.index b.numParams c.numFields 0 := by
  have both : ∀ f ∈ [Fact.ctorOf c.index m.former.index j, .ctorData c.index b.numParams c.numFields 0],
      f ∈ blockFacts b := fun f hf =>
    List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(c, j), List.mk_mem_zipIdx_iff_getElem?.mpr at_, hf⟩)⟩
  exact ⟨block_published h o _ (both _ (List.mem_cons_self ..)),
    block_published h o _ (both _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))⟩

end VLean.K.Nested.Formation.Sources
