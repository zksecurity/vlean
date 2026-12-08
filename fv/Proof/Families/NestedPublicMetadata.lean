import Spec.Rules.Families.NestedPublicCertificate
import Proof.TermAdmission.NestedPublication
import Proof.Families.NestedPublicMajors
import Proof.Families.NestedSyntacticReadings

/-!
The publication contract and literal metadata readings follow from the public
certificate. The private compilation is not an input of any theorem here.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness VLean.TermAdmission.NestedAgreements
  VLean.FamilySoundness.NestedCheckedInstall

theorem syntax_closed {u : Nat} {e : Expr} (h : Syntax u e) : Closed u e :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem piTail_stripP {e tail : Expr} {n : Nat} (h : PiTail e n tail) :
    stripP n e = some tail := by
  induction h with
  | pi_tail_nil => rfl
  | pi_tail_step _ _ _ _ _ ih => exact ih

theorem PublicCertificate.ctor_head {roles groups before p src w after}
    (cert : PublicCertificate roles groups before p src w after)
    {i j : Nat} {m : Member} {d : Constructor}
    (hm : p.original.members[i]? = some m) (hd : m.ctors[j]? = some d) :
    hdC (p.original.numParams + d.numFields) d.type =
      some (m.former.index, universes p.original.numUniverses 0) := by
  obtain ⟨body, args, tail, spine⟩ := cert.ctorHeads m (List.mem_of_getElem? hm) d (List.mem_of_getElem? hd)
  exact (show (stripP (p.original.numParams + d.numFields) d.type).bind headC = _ by
    rw [piTail_stripP tail]; exact headC_of_spine spine rfl)

theorem PublicCertificate.publicReadings {roles groups before p src w after}
    (cert : PublicCertificate roles groups before p src w after) : PublicReadings p := by
  have mentions (slots : List Nat) (e : Expr) : mentionsAny slots e = publicMentions slots e := by
    induction e <;> simp_all [mentionsAny, publicMentions]
  have pis (slots : List Nat) (e : Expr) : piDomainsMention slots e = publicPiMentions slots e := by
    induction e <;> simp_all [piDomainsMention, publicPiMentions, mentions]
  refine ⟨cert.formerTelescopes, ?_⟩
  simpa only [syntacticRecursive, publicRecursive, pis] using cert.recursiveFlag

theorem PublicCertificate.publicMajors {roles groups before p src w after}
    (cert : PublicCertificate roles groups before p src w after) : PublicMajors p := by
  refine ⟨cert.originalMajors, ?_⟩
  intro a ha
  obtain ⟨g, hg, m, hm, dom, body, us, args, tail, spine, outside, _⟩ := cert.auxRules a ha
  exact ⟨dom, body, m.former.index, us, args, tail, spine, outside⟩

theorem PublicCertificate.toPublication {roles groups before p src w after}
    (cert : PublicCertificate roles groups before p src w after) :
    NestedPublication roles before [] p after := by
  apply NestedPublication.ofPublic cert.publication
  · simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def]
      using cert.fresh.1
  · intro i hi
    have mem : ∃ c ∈ p.constants, c.index = i := by
      rcases hi with ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨e.constant, List.mem_append_left _ (List.mem_map_of_mem he), rfl⟩
      · exact ⟨a.constant, List.mem_append_right _ (List.mem_map_of_mem ha), rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem
    exact (cert.fresh.2 c hc).2
  · exact cert.originalNames
  · exact cert.auxNames
  · intro i j m d hm hd
    exact ⟨_, cert.ctor_head hm hd⟩
  · exact cert.ruleKeys
  · intro e he
    unfold Block.entries at he
    rcases List.mem_append.mp he with he | he
    · have univ : e.universes = p.original.numUniverses := by
        rcases List.mem_append.mp he with he | he
        · obtain ⟨⟨m, i⟩, hmi, rfl⟩ := List.mem_map.mp he
          rfl
        · obtain ⟨⟨m, i⟩, hmi, he⟩ := List.mem_flatMap.mp he
          obtain ⟨⟨d, j⟩, hdj, rfl⟩ := List.mem_map.mp he
          rfl
      rw [univ]
      exact syntax_closed (cert.bounds.1 e he)
    · obtain ⟨⟨m, i⟩, hmi, rfl⟩ := List.mem_map.mp he
      have hm := List.mk_mem_zipIdx_iff_getElem?.mp hmi
      let r : RecursorRecord := ⟨m.recursor, m.numIndices, m.ctors.map fun d => ⟨d.index, d.numFields, d.rhs⟩⟩
      have hr : r ∈ p.recursors := by
        exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_of_getElem? hm, rfl⟩)
      exact syntax_closed (cert.bounds.2 r hr).1
  · intro a ha
    exact syntax_closed (cert.bounds.2 a (List.mem_append_right _ ha)).1
  · intro r hr item hi
    exact syntax_closed ((cert.bounds.2 r hr).2 item hi)

theorem PublicCertificate.parsed {roles groups before p src w after}
    (cert : PublicCertificate roles groups before p src w after) (n : Names)
    (inj : Function.Injective n.constant) {sh : ConLeche.BlockShape}
    (read : ConLeche.readBlock p.original.numParams
      (VLean.FamilySoundness.NestedPublicBridge.records p n) = .ok sh) : ParsedNested p n sh := by
  refine ⟨shape_groups_of_heads p n (fun i j h => inj h) ?_ (fun _ _ _ _ hm hd => cert.ctor_head hm hd) read⟩
  have pub := cert.toPublication
  have h := (List.nodup_append.mp pub.indices).1
  unfold Block.entries at h
  simp only [List.map_append] at h
  exact formers_index p.original ▸ (List.nodup_append.mp (List.nodup_append.mp h).1).1

end VLean.Core.Families.Nested.PublicCheck
