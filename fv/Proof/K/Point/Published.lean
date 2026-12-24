import Proof.K.Point.Active

/-! A point remains usable at any later rank. The rank is a sequencing
constraint on K rows. Once the declaration is admitted the term rules
can use its public fields at every rank. -/

set_option autoImplicit false
namespace VLean.K.Point
open Core Core.Families Core.Admission
open FamilySoundness.NestedPublicContextFold

/-- Only fields which a later type or value lookup can observe. -/
structure Published (Γ : Context) (p : Core.Admission.Point) : Prop where
  type : ∀ q, Γ.1.constType p.index p.universes p.type q
  value : ∀ v, p.value.published? = some v → ∀ q, Γ.1.constValue p.index v q

variable {Γ : Context} {p : Core.Admission.Point}

theorem Published.publishPoint (other : Core.Admission.Point) (h : Published Γ p) :
    Published (Core.Admission.publishPoint Γ other) p :=
  ⟨fun q => .inl (h.type q), fun v hv q => .inl (h.value v hv q)⟩

theorem Published.publishQuotient (other : QuotientEntry) (h : Published Γ p) :
    Published (Core.Admission.publishQuotient Γ other) p := by
  cases hp : other.part <;> simp only [Core.Admission.publishQuotient, hp] <;>
    exact ⟨fun q => .inl (h.type q), fun v hv q => .inl (h.value v hv q)⟩

theorem Published.now (Γ : Context) (p : Core.Admission.Point) :
    Published (Core.Admission.publishPoint Γ p) p :=
  ⟨fun _ => .inr ⟨rfl, rfl, rfl⟩, fun _ hv _ => .inr ⟨rfl, hv⟩⟩

theorem published_of_mem : ∀ {decls : List Declaration} {ctx : Context}, Admits decls ctx →
    Declaration.point p ∈ decls → Published ctx p
  | _, _, .empty, mem => by contradiction
  | _, _, .point previous _ step, mem => by
    cases step
    rcases List.mem_cons.mp mem with same | old
    · cases Declaration.point.inj same
      exact Published.now _ _
    · exact (published_of_mem previous old).publishPoint _
  | _, _, .quotient previous _ step, mem => by
    cases step
    exact (published_of_mem previous ((List.mem_cons.mp mem).resolve_left (by simp))).publishQuotient _
  | _, _, .family previous _ _ _ step, mem => by
    obtain ⟨rfl, _⟩ := familyStep_published step
    have old := published_of_mem previous ((List.mem_cons.mp mem).resolve_left (by simp))
    exact ⟨fun q => .inl (old.type q), old.value⟩
  | _, _, .nested previous _ _ step, mem => by
    have pub := step.publication
    subst pub
    have old := published_of_mem previous ((List.mem_cons.mp mem).resolve_left (by simp))
    exact ⟨fun q => .inl (.inl (old.type q)), old.value⟩

/-- For example, two batches can supply different proofs of the same
theorem. The public fields relevant to these reads still coincide. -/
theorem Published.of_same_fields {other : Core.Admission.Point} (h : Published Γ p)
    (index : p.index = other.index) (arity : p.universes = other.universes)
    (type : p.type = other.type) (value : p.value.published? = other.value.published?) :
    Published Γ other := by
  constructor
  · rw [← index, ← arity, ← type]
    exact h.type
  · rw [← index, ← value]
    exact h.value

end VLean.K.Point
