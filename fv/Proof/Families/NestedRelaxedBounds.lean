import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-!
The stored syntax bounds of a relaxed nested publication, independently of
the history induction. These lemmas let the source-view and stored-model
proofs read the public bounds without a private typing certificate.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedBounds
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested
  VLean.Core.Families.Nested.PublicCheck

theorem entrySyntax {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {e : Entry} (he : e ∈ p.original.entries) :
    Syntax e.universes e.constant.type := by
  unfold Block.entries at he
  rcases List.mem_append.mp he with he | he
  · have arity : e.universes = p.original.numUniverses := by
      rcases List.mem_append.mp he with hf | hc
      · obtain ⟨⟨m, i⟩, hmi, rfl⟩ := List.mem_map.mp hf
        rfl
      · obtain ⟨⟨m, i⟩, hmi, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨⟨c, j⟩, hcj, rfl⟩ := List.mem_map.mp hc
        rfl
    rw [arity]
    exact cert.bounds.1 e he
  · obtain ⟨⟨m, i⟩, hmi, rfl⟩ := List.mem_map.mp he
    have hm := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hmi)
    exact (cert.bounds.2 ⟨m.recursor, m.numIndices,
      m.ctors.map fun c => ⟨c.index, c.numFields, c.rhs⟩⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩))).1

theorem entryBounds {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {e : Entry} (he : e ∈ p.original.entries) :
    exprLpb e.constant.type ≤ e.universes ∧ e.constant.type.fvb = 0 := by
  have h := entrySyntax cert he
  exact ⟨h.2.2, h.2.1⟩

theorem formerSyntax {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {m : Member} (hm : m ∈ p.original.members) :
    Syntax p.original.numUniverses m.former.type := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact cert.bounds.1 ⟨m.former, .former i, p.original.numUniverses⟩
    (List.mem_append_left _ (List.mem_map.mpr
      ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, rfl⟩))

theorem constructorSyntax {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {e : Entry} (he : e ∈ p.original.constructors) :
    Syntax p.original.numUniverses e.constant.type :=
  cert.bounds.1 e (List.mem_append_right _ he)

theorem recursorSyntax {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {r : RecursorRecord} (hr : r ∈ p.recursors) :
    Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
      ∀ row ∈ r.rules,
        Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs :=
  cert.bounds.2 r hr

end VLean.FamilySoundness.NestedRelaxedBounds
