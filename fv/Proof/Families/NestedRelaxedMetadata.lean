import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedPublicMetadata
import Proof.Families.NestedPublicShape

/-!
# The relaxed public certificate's metadata, readings and block shape

The relaxed certificate keeps the raw geometry of the strict one: the structure and freshness fields,
the stored-term bounds, the literal telescope, recursion, head, major and auxiliary-rule readings, the
rule keys, the result sort of the formers (`formersSort`, read at the first former and not typed), and
the publication. Its other fields are the typed, compared and selected readings at stage bundles,
which none of these results reads. Each theorem here is the proof of the strict one, run against
`RelaxedCertificate`:

* `toPublication`, `publicReadings`, `publicMajors`, `parsed`;
* `readBlock_relaxed`: the public records at any injective naming read as `shapeAt n p w.sort`;
* `readBlock_relaxedPositional`: at the positional naming, as `PublicCheck.shape`;
* `readBlock_relaxedRenamed`: at any injective naming and any map `r` sending each positional constant
  name to the naming's, as the renamed positional shape `renameBlockShape r (shape p w.sort)`.

No field of the strict certificate outside the relaxed one is used, no `Admits` is activated and the
strict certificate is never built.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core VLean.CoreSoundness VLean.TermAdmission.NestedAgreements
  VLean.FamilySoundness.NestedCheckedInstall

theorem RelaxedCertificate.ctor_head {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after)
    {i j : Nat} {m : Member} {d : Constructor}
    (hm : p.original.members[i]? = some m) (hd : m.ctors[j]? = some d) :
    hdC (p.original.numParams + d.numFields) d.type =
      some (m.former.index, universes p.original.numUniverses 0) := by
  obtain ⟨body, args, tail, spine⟩ := cert.ctorHeads m (List.mem_of_getElem? hm) d (List.mem_of_getElem? hd)
  exact (show (stripP (p.original.numParams + d.numFields) d.type).bind headC = _ by
    rw [piTail_stripP tail]; exact headC_of_spine spine rfl)

theorem RelaxedCertificate.publicReadings {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : PublicReadings p := by
  have mentions (slots : List Nat) (e : Expr) : mentionsAny slots e = publicMentions slots e := by
    induction e <;> simp_all [mentionsAny, publicMentions]
  have pis (slots : List Nat) (e : Expr) : piDomainsMention slots e = publicPiMentions slots e := by
    induction e <;> simp_all [piDomainsMention, publicPiMentions, mentions]
  refine ⟨cert.formerTelescopes, ?_⟩
  simpa only [syntacticRecursive, publicRecursive, pis] using cert.recursiveFlag

theorem RelaxedCertificate.publicMajors {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : PublicMajors p := by
  refine ⟨cert.originalMajors, ?_⟩
  intro a ha
  obtain ⟨g, hg, m, hm, dom, body, us, args, tail, spine, outside, _⟩ := cert.auxRules a ha
  exact ⟨dom, body, m.former.index, us, args, tail, spine, outside⟩

theorem RelaxedCertificate.toPublication {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after) :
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

theorem RelaxedCertificate.parsed {roles annotations groups before p src w after}
    (cert : RelaxedCertificate roles annotations groups before p src w after) (n : Names)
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

namespace VLean.FamilySoundness.NestedPublicShape
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)

theorem relaxed_formerNodup {roles annotations groups before p src w after}
    (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after) :
    (p.original.members.map (·.former.index)).Nodup := by
  have h1 := (List.nodup_append.mp (by
    have := cert.fresh.1
    simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] using this)).1
  unfold Block.entries at h1
  simp only [List.map_append, List.map_map, Function.comp_def] at h1
  have := (List.nodup_append.mp (List.nodup_append.mp h1).1).1
  rwa [show (p.original.formers.map fun x => x.constant.index) =
    p.original.members.map (·.former.index) from formers_index p.original] at this

/-- **The public records read as the declared shape**, at any injective naming. -/
theorem readBlock_relaxed {roles annotations groups before p src w after}
    (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) :
    ConLeche.readBlock p.original.numParams (records p n) = .ok (shapeAt n p w.sort) := by
  obtain ⟨m0, ms, hm⟩ : ∃ m0 ms, p.original.members = m0 :: ms := by
    cases h : p.original.members with
    | nil => exact absurd h cert.originals
    | cons a b => exact ⟨a, b, rfl⟩
  have m0mem : m0 ∈ p.original.members := by rw [hm]; exact List.mem_cons_self ..
  refine readBlock_public p n inj w.sort (relaxed_formerNodup cert) m0 ms hm cert.formerTelescopes ?_ ?_ ?_ ?_
  · -- the result sort
    obtain ⟨ds, u, hs, hl⟩ := cert.formerTelescopes m0 m0mem
    have inShape : (⟨(PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former),
        PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former, m0.numIndices,
        m0.ctors.map fun k => (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) k.toConstant,
          k.numFields)⟩ : ConLeche.MemberShape) ∈ (PublicCheck.shape p w.sort).members := by
      simp only [PublicCheck.shape, hm, List.map_cons]
      exact List.mem_cons_self ..
    obtain ⟨ds', hds'⟩ := cert.formersSort _ inShape
    have pos := stripPis_spine (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses))
      m0.former.type hs
    have hds'' : ConLeche.Expr.stripPis (p.original.numParams + m0.numIndices)
        (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former).type =
        some (ds', .sort w.sort) := hds'
    have e1 : (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former).type =
        term (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses)) id m0.former.type := rfl
    rw [e1, ← hl, pos] at hds''
    simp only [Option.some.injEq, Prod.mk.injEq] at hds''
    have sortEq : w.sort = level (declarationNames n (familyFormals p.original.numUniverses)) u := by
      have := hds''.2
      simp only [term, ConLeche.Expr.sort.injEq] at this
      rw [← this]
      exact level_names (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses))
        (declarationNames n (familyFormals p.original.numUniverses)) (fun i => rfl) u
    have mine := stripPis_spine (declarationNames n (familyFormals p.original.numUniverses)) m0.former.type hs
    refine ⟨ds.map (term (declarationNames n (familyFormals p.original.numUniverses)) id), ?_⟩
    rw [sortEq, ← hl]
    exact mine
  · intro i j m d hi hj
    obtain ⟨body, args, hp, hsp⟩ := cert.ctorHeads m (List.mem_of_getElem? hi) d (List.mem_of_getElem? hj)
    have strip := stripP_of_piTail hp
    unfold hdC
    rw [strip]
    exact headC_of_spine hsp rfl
  · intro i m hi
    obtain ⟨dom, body, args, hp, hsp, -⟩ := cert.originalMajors m (List.mem_of_getElem? hi)
    exact ⟨dom, body, _, stripP_of_piTail hp, headC_of_spine hsp rfl⟩
  · intro a ha
    obtain ⟨g, -, m, -, dom, body, us, args, hp, hsp, out, -⟩ := cert.auxRules a ha
    exact ⟨dom, body, m.former.index, us, stripP_of_piTail hp, headC_of_spine hsp rfl, out⟩

/-- The positional reading: the public records at `indexNames` read as the certificate's shape. -/
theorem readBlock_relaxedPositional {roles annotations groups before p src w after}
    (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after) :
    ConLeche.readBlock p.original.numParams (records p PublicCheck.indexNames) =
      .ok (PublicCheck.shape p w.sort) := by
  rw [shape_eq]
  exact readBlock_relaxed cert PublicCheck.indexNames (fun i j h => by
    simpa [PublicCheck.indexNames] using h)

/-- **The public records at any injective naming read as the renamed declared shape.** -/
theorem readBlock_relaxedRenamed {roles annotations groups before p src w after}
    (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ c, r (PublicCheck.indexNames.constant c) = n.constant c) :
    ConLeche.readBlock p.original.numParams (records p n) =
      .ok (VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape r (PublicCheck.shape p w.sort)) := by
  rw [shapeAt_rename p n w.sort r hr]
  exact readBlock_relaxed cert n inj

end VLean.FamilySoundness.NestedPublicShape
