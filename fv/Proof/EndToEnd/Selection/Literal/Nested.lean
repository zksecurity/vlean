import Proof.EndToEnd.Selection.Literal.Terms
import Proof.K.History.Closure

/-! The literal leaves of a nested block are paid for by the context before it.

Each stage of the certificate infers its terms in its own view, but a literal
always reads the preceding context. Every stored term of the block is closed,
so `of_infer` covers all of its leaves. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Literal
open Core Core.Families
open Core.Families.Nested (PublicBlock SourceGroup RecursorRecord)
open Core.Families.Nested.PublicCheck

variable {roles : Roles} {ann : Nat → Option Nat} {groups : List SourceGroup} {before after : Context}
  {p : PublicBlock} {src : Sources before groups} {w : RelaxedWitness}

private theorem former_safe (cert : RelaxedCertificate roles ann groups before p src w after)
    {m : Member} (mem : m ∈ p.original.members) (closed : m.former.type.fvb = 0) :
    Safe before.1 m.former.type := by
  obtain ⟨_, typed⟩ := cert.formersTyped _ (List.mem_map_of_mem mem)
  exact of_infer typed closed

private theorem ctor_safe (cert : RelaxedCertificate roles ann groups before p src w after)
    {m : Member} (mem : m ∈ p.original.members) {c : Constructor} (inside : c ∈ m.ctors)
    (closed : c.type.fvb = 0) : Safe before.1 c.type := by
  obtain ⟨_, typed⟩ :=
    (cert.ctors _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem inside)).typed
  exact of_infer typed closed

private theorem recursor_safe (cert : RelaxedCertificate roles ann groups before p src w after)
    {r : RecursorRecord} (mem : r ∈ p.recursors) : Safe before.1 r.constant.type := by
  obtain ⟨_, hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, typed⟩ := cert.streamTyped _
    (List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
  exact of_infer typed (cert.bounds.2 r mem).1.2.1

/-- **The declared types and the rule right sides of a nested block use only
literals supported by the context before the block.** -/
theorem nested_safe (cert : RelaxedCertificate roles ann groups before p src w after) :
    (∀ c ∈ p.constants, Safe before.1 c.type) ∧
      (∀ r ∈ p.recursors, ∀ k ∈ r.rules, Safe before.1 k.rhs) := by
  refine ⟨fun c mem => ?_, fun r mem k inside => ?_⟩
  · rcases List.mem_append.mp mem with original | auxiliary
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp original
      rcases List.mem_append.mp he with old | recursor
      · have closed : e.constant.type.fvb = 0 := (cert.bounds.1 e old).2.1
        rcases List.mem_append.mp old with former | ctor
        · obtain ⟨⟨m, i⟩, hit, rfl⟩ := List.mem_map.mp former
          exact former_safe cert
            (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit)) closed
        · obtain ⟨⟨m, i⟩, hit, row⟩ := List.mem_flatMap.mp ctor
          obtain ⟨⟨c, j⟩, hj, rfl⟩ := List.mem_map.mp row
          exact ctor_safe cert (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit))
            (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hj)) closed
      · obtain ⟨⟨m, i⟩, hit, rfl⟩ := List.mem_map.mp recursor
        exact recursor_safe cert (r := ⟨m.recursor, _, _⟩) (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit))))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp auxiliary
      exact recursor_safe cert (List.mem_append_right _ hr)
  · obtain ⟨_, typed⟩ := Core.Families.RelaxedPrefixReferences.rule_typed cert mem inside
    exact of_infer typed ((cert.bounds.2 r mem).2 k inside).2.1

end VLean.EndToEnd.Selection.Literal

#print axioms VLean.EndToEnd.Selection.Literal.nested_safe
