import Proof.TermAdmission.NestedPublication
import Proof.Families.NestedPublicShape

/-!
The public certificate supplies exactly the publication contract consumed
by the history installer. This step reads only freshness, public result
heads, names, bounds and publication; it uses no private certificate.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.NestedAgreements
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested
open VLean.Core.Families.Nested.PublicCheck

private theorem closed_of_syntax {n : Nat} {e : Expr} (h : Syntax n e) : Closed n e :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem public_entry_closed {roles groups before after p src w}
    (cert : PublicCertificate roles groups before p src w after) :
    ∀ e ∈ p.original.entries, Closed e.universes e.constant.type := by
  intro e he
  unfold Block.entries at he
  rcases List.mem_append.mp he with he | he
  · have bound := cert.bounds.1 e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp he
      exact closed_of_syntax bound
    · obtain ⟨⟨m, i⟩, hm, hc⟩ := List.mem_flatMap.mp he
      obtain ⟨⟨c, j⟩, hc, rfl⟩ := List.mem_map.mp hc
      exact closed_of_syntax bound
  · obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp he
    have mem : m ∈ p.original.members :=
      List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    exact closed_of_syntax (cert.bounds.2
      ⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index, k.numFields, k.rhs⟩⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨m, mem, rfl⟩))).1

theorem public_toPublication {roles groups before after p src w}
    (cert : PublicCertificate roles groups before p src w after) :
    NestedPublication roles before [] p after := by
  apply NestedPublication.ofPublic cert.publication
  · simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def]
      using cert.fresh.1
  · intro i hi u t q typed
    have mem : ∃ c ∈ p.constants, c.index = i := by
      rcases hi with ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨e.constant, List.mem_append_left _ (List.mem_map_of_mem he), rfl⟩
      · exact ⟨a.constant, List.mem_append_right _ (List.mem_map_of_mem ha), rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem
    exact (cert.fresh.2 c hc).2 u t q typed
  · exact cert.originalNames
  · exact cert.auxNames
  · intro i j m c hm hc
    obtain ⟨body, args, tail, spine⟩ := cert.ctorHeads m (List.mem_of_getElem? hm)
      c (List.mem_of_getElem? hc)
    exact ⟨universes p.original.numUniverses 0, by
      unfold hdC
      rw [VLean.FamilySoundness.NestedPublicShape.stripP_of_piTail tail]
      exact headC_of_spine spine rfl⟩
  · exact cert.ruleKeys
  · exact public_entry_closed cert
  · intro a ha
    exact closed_of_syntax (cert.bounds.2 a (List.mem_append_right _ ha)).1
  · intro r hr item hi
    exact closed_of_syntax ((cert.bounds.2 r hr).2 item hi)

end VLean.TermAdmission.NestedAgreements
