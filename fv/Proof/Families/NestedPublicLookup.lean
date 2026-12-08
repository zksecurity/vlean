import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Raw positive type lookups in the fixed public views. This module has no
history or target-checker dependency, so rule-reference preservation can use
these readings before the admission-history model is built. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicSourceCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested
open VLean.Core.Families.Nested.PublicCheck

theorem record_name (e : SourceEntry) : e.record.name = indexNames.constant e.index := by
  cases e <;> rfl

theorem indexNames_constant_inj {i j : Nat} (h : indexNames.constant i = indexNames.constant j) : i = j := by
  simpa [indexNames] using h

/-- Every stored source entry has a type fact in `before`. -/
theorem sources_lookup {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    {i : Nat} {ci : ConLeche.ConstantInfo} (h : src.environment.find? (indexNames.constant i) = some ci) :
    ∃ a t q, before.1.constType i a t q := by
  unfold ConLeche.Env.find? at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Sources.environment, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  rw [beq_iff_eq, record_name] at hp
  have := indexNames_constant_inj hp
  subst this
  obtain ⟨⟨q, hq⟩, -⟩ := src.valid e he
  exact ⟨e.arity, e.type, q, hq⟩

/-- Every stored constant named by a slot has a type fact at the stage. -/
def Lookup (stage : Context) (view : ConLeche.Env) : Prop :=
  ∀ i ci, view.find? (indexNames.constant i) = some ci → ∃ a t q, stage.1.constType i a t q

theorem lookup_append {stage : Context} {view : ConLeche.Env} {extra : List ConLeche.ConstantInfo}
    (hbase : Lookup stage view)
    (hextra : ∀ ci ∈ extra, ∀ i, ci.name = indexNames.constant i →
      ∃ a t q, stage.1.constType i a t q) :
    Lookup stage ⟨view.consts ++ extra, view.tables⟩ := by
  intro i ci h
  unfold ConLeche.Env.find? at h
  rw [List.find?_append] at h
  cases hb : List.find? (fun x => x.name == indexNames.constant i) view.consts with
  | some c =>
    rw [hb] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    exact hbase i c (by unfold ConLeche.Env.find?; exact hb)
  | none =>
    rw [hb] at h
    simp only [Option.none_or] at h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    exact hextra ci hm i (by simpa using hp)

theorem lookup_extendView {stage : Context} {view : ConLeche.Env} {ps : List ConLeche.Name}
    {cs : List Constant} (hbase : Lookup stage view)
    (hcs : ∀ c ∈ cs, ∃ a t q, stage.1.constType c.index a t q) :
    Lookup stage (extendView view ps cs) := by
  apply lookup_append hbase
  intro ci hci i hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hci
  have := indexNames_constant_inj hn
  subst this
  exact hcs c hc

/-- The staged constant types contain the preceding ones. -/
def Mono (s s' : Context) : Prop := ∀ i a t q, s.1.constType i a t q → s'.1.constType i a t q

theorem lookup_mono {s s' : Context} {view : ConLeche.Env} (hm : Mono s s') (h : Lookup s view) :
    Lookup s' view := fun i ci hci =>
  let ⟨a, t, q, hq⟩ := h i ci hci
  ⟨a, t, q, hm i a t q hq⟩

theorem lookup_sources {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    Lookup before src.environment := fun _ _ h => sources_lookup src h

theorem mono_withTypes (base : Context) (b : Block) (roles : Roles) (entries : List Entry) :
    Mono base (withTypes base b roles entries) := fun _ _ _ _ h => Or.inl h

theorem withTypes_type (base : Context) (b : Block) (roles : Roles) {entries : List Entry} {e : Entry}
    (he : e ∈ entries) :
    ∃ a t q, (withTypes base b roles entries).1.constType e.constant.index a t q :=
  ⟨e.universes, e.constant.type, 0, Or.inr ⟨e, he, rfl, rfl, rfl⟩⟩

theorem mono_auxTypes (p : PublicBlock) (Γ : Context) (typed : Bool) : Mono Γ (p.auxTypes Γ typed) :=
  fun _ _ _ _ h => Or.inl h

/-- The constants of a typed list of entries have type facts at their stage. -/
theorem typed_constants (base : Context) (b : Block) (roles : Roles) {entries : List Entry} :
    ∀ c ∈ entries.map (·.constant), ∃ a t q, (withTypes base b roles entries).1.constType c.index a t q := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact withTypes_type base b roles he

section Bundles
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (src : Sources before groups)
  (p : PublicBlock)

theorem lookup_formerView :
    Lookup (formerStage before p roles) (formerView src p) :=
  lookup_extendView (lookup_mono (mono_withTypes before p.original roles p.original.formers)
    (lookup_sources src)) (typed_constants before p.original roles)

theorem lookup_ctorView :
    Lookup (ctorStage before p roles) (ctorView src p) :=
  lookup_extendView (lookup_mono (mono_withTypes before p.original roles _)
    (lookup_sources src)) (typed_constants before p.original roles)

theorem generatedConsts_named (recs : List ConLeche.RecShape) (gtys : List ConLeche.Expr)
    (hr : ∀ r ∈ recs, ∃ x ∈ p.recursors, r.cvR.name = indexNames.constant x.constant.index) :
    ∀ cv ∈ generatedConsts recs gtys, ∃ x ∈ p.recursors, cv.name = indexNames.constant x.constant.index := by
  intro cv hcv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv
  obtain ⟨x, hx, hxn⟩ := hr q.1 (List.of_mem_zip hq).1
  exact ⟨x, hx, hxn⟩

theorem shape_recs_named (sort : ConLeche.Level) :
    ∀ r ∈ (shape p sort).recs, ∃ x ∈ p.recursors, r.cvR.name = indexNames.constant x.constant.index := by
  intro r hr
  simp only [shape] at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact ⟨q.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq), rfl⟩

/-- A recursor record of the public block has a type fact at the rules' stage. -/
theorem recursor_typed (x : RecursorRecord) (hx : x ∈ p.recursors) :
    ∃ a t q, (ruleStage before p roles).1.constType x.constant.index a t q := by
  unfold PublicBlock.recursors at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨a, t, q, hq⟩ := withTypes_type before p.original roles
      (entries := p.original.entries)
      (e := ⟨m.recursor, .recursor j, p.original.numUniverses + p.original.large.toNat⟩)
      (by
        unfold Block.entries Block.recursors
        simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨(m, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩)
    exact ⟨a, t, q, mono_auxTypes p _ true _ _ _ _ hq⟩
  · exact ⟨_, _, 0, Or.inr ⟨rfl, x, h, rfl, rfl, rfl⟩⟩

end Bundles

end VLean.FamilySoundness.NestedPublicSourceCertificate
