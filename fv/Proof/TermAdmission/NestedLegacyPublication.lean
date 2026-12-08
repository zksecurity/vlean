import Proof.TermAdmission.NestedHistoryInstall

/-!
# From the private certificate to the public publication facts

The legacy admission step carries a private compilation. Its public consequences, the facts that the
installation proofs read (`NestedPublication`), are derived here, with the private hidden slots of
the compiler as the proof-side `hidden` list. The installation theorems themselves never see the
certificate.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.NestedAgreements
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness

/-- The public indices are distinct. -/
theorem cert_indices {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    (p.original.entries.map (·.constant.index)).Nodup ∧
    (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup := by
  have h1 := (List.nodup_append.mp cert.fresh.1).1
  exact ⟨(List.nodup_append.mp h1).1, h1⟩

/-! ## Distinct rule keys -/

theorem nodup_of_inj_at {α β : Type} (f : α → β) :
    ∀ (l : List α), (∀ (j j' : Nat) (x y : α), l[j]? = some x → l[j']? = some y → f x = f y → j = j') →
      (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,nodup_of_inj_at f l fun j j' x y hx hy e => ?_⟩
    · intro mem
      obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
      obtain ⟨j,hj⟩ := List.getElem?_of_mem hy
      have := h 0 (j + 1) a y rfl (by simpa using hj) e.symm
      omega
    · have := h (j + 1) (j' + 1) x y (by simpa using hx) (by simpa using hy) e
      omega

theorem block_ctor_nodup (b : Block) (nd : (b.entries.map (·.constant.index)).Nodup)
    {m : Member} (hm : m ∈ b.members) : (m.ctors.map (·.index)).Nodup := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  apply nodup_of_inj_at
  intro j j' x y hx hy e
  have mem {d : Constructor} {j : Nat} (hj : m.ctors[j]? = some d) :
      (⟨d.toConstant,.ctor i j,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map.mpr
        ⟨(d,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩))
  have same := unique_of_nodup_map (·.constant.index) _ nd _ (mem hx) _ (mem hy) e
  have pos := congrArg Entry.position same
  simp only [Position.ctor.injEq] at pos
  exact pos.2

theorem sublist_flatMap {α β : Type} (f : α → List β) :
    ∀ (l : List α) {x : α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | [], _, h => nomatch h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap f l h).trans (List.sublist_append_right _ _)


/-- The constructors of every member of an earlier source group have distinct indices. -/
theorem source_ctors_nodup {prior : List Declaration} {Γ : Context} (prev : Admits prior Γ) :
    ∀ g ∈ sourceGroups prior, ∀ m ∈ g.members, (m.ctors.map (·.index)).Nodup := by
  have idx := indicesDistinct prev
  have comp : ∀ d ∈ prior, (d.constants.map Prod.fst).Nodup := by
    intro d hd
    have : (historyEntries prior).map Prod.fst = prior.flatMap fun d => d.constants.map Prod.fst := by
      simp [historyEntries,List.map_flatMap]
    rw [this] at idx
    exact (sublist_flatMap (fun d : Declaration => d.constants.map Prod.fst) prior hd).nodup idx
  intro g hg m hm
  obtain ⟨d,hd,hdg⟩ := List.mem_filterMap.mp hg
  have viaBlock (b : Block) (nd : (b.entries.map (·.constant.index)).Nodup) (hgb : g = SourceGroup.ofBlock b) :
      (m.ctors.map (·.index)).Nodup := by
    subst hgb
    obtain ⟨mm,hmm,rfl⟩ := List.mem_map.mp hm
    simpa [List.map_map,Function.comp_def] using block_ctor_nodup b nd hmm
  cases d with
  | point _ => simp at hdg
  | quotient _ => simp at hdg
  | family b =>
    have hgb : g = SourceGroup.ofBlock b := (Option.some.inj hdg).symm
    apply viaBlock b _ hgb
    have := comp _ hd
    simpa [Declaration.constants,List.map_map,Function.comp_def] using this
  | nested p' =>
    have hgb : g = SourceGroup.ofBlock p'.original := (Option.some.inj hdg).symm
    apply viaBlock p'.original _ hgb
    have := comp _ hd
    simp only [Declaration.constants,List.map_map,Function.comp_def,PublicBlock.constants,List.map_append] at this
    exact (List.nodup_append.mp this).1


/-- **The rule keys of a published recursor are distinct.** Original rules are the member's
constructors; an auxiliary's rules read the constructor keys of its source member in order. -/
theorem rule_keys {roles ann c p shadow layout aux after} {prior : List Declaration}
    (cert : Certificate roles ann c p shadow layout aux after)
    (prev : Admits prior c.before) (sources : c.sources = sourceGroups prior) :
    ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup := by
  intro x hx
  unfold PublicBlock.recursors at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    have := block_ctor_nodup p.original (cert_indices cert).1 hm
    simpa [List.map_map,Function.comp_def] using this
  · obtain ⟨t,ht⟩ := List.getElem?_of_mem hx
    have tBound : t < aux.length := cert.count.1 ▸ (List.getElem?_eq_some_iff.mp ht).1
    let a := aux[t]
    have aAt : aux[t]? = some a := List.getElem?_eq_getElem tBound
    obtain ⟨seen,origScan,copyScan⟩ := cert.compiled
    obtain ⟨group,levels,args,params,copies,pre,post,j,s,eq,hk,hgroup,avail,hl,hargs,hloc,hcount,hs,hcopy,copyOne⟩ :=
      (Compiled.origin ⟨seen,origScan,copyScan⟩ aAt).copyGroup
    have src : a.source = s := copyOne.source
    have shLen : a.shadow.ctors.length = s.ctors.length := copyOne.ctorCounts.2
    have nd := source_ctors_nodup prev group (sources ▸ hgroup) s (List.mem_of_getElem? hs)
    -- positions of the auxiliary recursor
    have lenEq : c.originalShadows.length = p.original.members.length := by
      have := origScan.length_eq
      rw [cert.original] at this
      exact this.symm
    have recAt : p.recursors[p.original.members.length + t]? = some x := by
      unfold PublicBlock.recursors
      rw [List.getElem?_append_right (by simp),List.length_map]
      simpa using ht
    have sAt : shadow.members[p.original.members.length + t]? = some a.shadow := by
      rw [cert.shadowMembers,List.getElem?_append_right (by omega),lenEq]
      simp [aAt]
    have keyAt : (ctorKeys p aux)[p.original.members.length + t]? = some (s.ctors.map (·.index)) := by
      unfold ctorKeys
      rw [List.getElem?_append_right (by simp),List.length_map]
      simp [aAt,src]
    have rd := cert.restored _ a.shadow x _ sAt recAt keyAt
    have lenRules : x.rules.length = s.ctors.length := rd.count.trans shLen
    have same : x.rules.map (·.ctor) = s.ctors.map (·.index) := by
      apply List.ext_getElem?
      intro j'
      by_cases lt : j' < x.rules.length
      · obtain ⟨item,hitem⟩ : ∃ item, x.rules[j']? = some item := ⟨_,List.getElem?_eq_getElem lt⟩
        have ctorLt : j' < a.shadow.ctors.length := by omega
        obtain ⟨k',hk'⟩ : ∃ k', a.shadow.ctors[j']? = some k' := ⟨_,List.getElem?_eq_getElem ctorLt⟩
        have key := (rd.rules j' k' item hk' hitem).1
        simpa [hitem] using key.symm
      · have a1 : (x.rules.map (·.ctor))[j']? = none := by simp; omega
        have a2 : (s.ctors.map (·.index))[j']? = none := by simp; omega
        rw [a1,a2]
    rw [same]
    simpa using nd

theorem cert_fresh {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {i : Nat} (h : NewIdx p i) :
    Fresh c.before i := by
  have hit : i ∈ (p.original.entries.map (·.constant.index) ++
      p.auxiliary.map (·.constant.index)) ++ c.hidden := by
    rcases h with ⟨e,he,rfl⟩ | ⟨a,ha,rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  intro u t q ht
  exact (cert.fresh.2 _ (by simpa only [List.append_assoc] using hit)).2 u t q ht

theorem cert_types {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    ∀ e ∈ p.original.entries, Closed e.universes e.constant.type := by
  intro e he
  have of_syntax {u : Nat} {t : Expr} (h : PublicSyntax c u t) : Closed u t := ⟨h.2.1, h.1, h.2.2.1⟩
  unfold Block.entries at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp he
      exact of_syntax (cert.formers m (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm))).2.1
    · have he' := he
      obtain ⟨⟨m, i⟩, -, hk⟩ := List.mem_flatMap.mp he'
      simp only [List.mem_map] at hk
      obtain ⟨⟨k, j⟩, -, rfl⟩ := hk
      exact of_syntax (cert.constructors _ he).1
  · obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp he
    exact of_syntax (cert.recursors ⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index, k.numFields, k.rhs⟩⟩
      (List.mem_append_left _ (List.mem_map.mpr
        ⟨m, List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hm), rfl⟩))).1

/-- **The public facts of a legacy admission step.** -/
theorem Certificate.toPublication {roles ann c p shadow layout aux after} {prior : List Declaration}
    (cert : Certificate roles ann c p shadow layout aux after)
    (prev : Admits prior c.before) (sources : c.sources = sourceGroups prior) :
    NestedPublication roles c.before c.hidden p after := by
  have of_syntax {u : Nat} {t : Expr} (h : PublicSyntax c u t) : Closed u t := ⟨h.2.1, h.1, h.2.2.1⟩
  exact ⟨cert.publication, (cert_indices cert).2, fun i h => cert_fresh cert h, cert.originalNames,
    cert.auxNames, fun i j m d hi hj => ⟨c.levels, cert.originalCtor_head hi hj⟩,
    rule_keys cert prev sources, cert_types cert,
    fun a ha => of_syntax (cert.recursors a (List.mem_append_right _ ha)).1,
    fun x hx item hi => of_syntax ((cert.recursors x hx).2.2 item hi).1⟩


theorem ctorArity_admits {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) : CtorArity Γ := by
  induction h with
  | empty => intro k c j h; exact h.elim
  | point _ _ step ih =>
    cases step
    exact ctorArity_publish ih _ _ _ _ _ _ _ _ _ _
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> exact ctorArity_publish ih _ _ _ _ _ _ _ _ _ _
  | family _ _ _ _ step ih =>
    rw [familyResult step]
    exact ctorArity_family ih _ _
  | nested previous sources _ _ _ step ih =>
    exact ctorArity_nested (Certificate.toPublication step previous sources) ih

end VLean.TermAdmission.NestedAgreements

namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche (BlockShape ConstantInfo Env)
open ConLeche.Model ConLeche.Sem
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.FamilySoundness.NestedCheckedInstall (ParsedNested nestedCompletion)

/-- The legacy admission step: its certificate gives the public facts of the publication. -/
theorem HistoryModel.nestedExtensionOfAccepted {V : Type _} [ConLeche.SetTheory V]
    {prior after p n a base shape E roles ann c shadow layout aux}
    (s : HistoryModel V prior c.before n a base)
    (prev : Admits prior c.before) (step : Admits (.nested p :: prior) after)
    (sources : c.sources = sourceGroups prior)
    (cert : Certificate roles ann c p shadow layout aux after)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p n) p.original.numParams) = .ok E)
    (nat : NatFacts s.env)
    (unreserved : ∀ c ∈ records p n, ConLeche.reservedBasisNames.contains c.name = false)
    (readings : PublicReadings p) (majors : PublicMajors p)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none)
    (pinned : PinnedNames (.nested p :: prior) n) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested n ex.after.env p ∧ NestedIotaReads ex.after.model.normalize n p :=
  s.nestedExtensionOfPublication (owned prev).1 (NestedAgreements.ctorArity_admits prev)
    (NestedAgreements.Certificate.toPublication cert prev sources) hread parsed accepted nat unreserved
    readings majors rolesNone pinned

/-- The legacy admission step at the small basis. -/
theorem SmallBasis.nestedExtensionOfAccepted {V : Type _} [ConLeche.SetTheory V]
    {xs final prior after p a shape E roles ann c shadow layout aux}
    (hist : Admits xs final) (suffix : (.nested p :: prior) <:+ xs)
    (s : HistoryModel V prior c.before (basisNames xs) a SmallBasis.env)
    (prev : Admits prior c.before) (step : Admits (.nested p :: prior) after)
    (sources : c.sources = sourceGroups prior)
    (cert : Certificate roles ann c p shadow layout aux after)
    (basis : Keeps SmallBasis.env s.env)
    (hread : ConLeche.readBlock p.original.numParams
      (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) = .ok shape)
    (parsed : ParsedNested p (basisNames xs) shape)
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (VLean.FamilySoundness.NestedPublicBridge.records p (basisNames xs)) p.original.numParams) = .ok E)
    (readings : PublicReadings p) (majors : PublicMajors p)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none) :
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (basisNames xs) ex.after.env p ∧ NestedIotaReads ex.after.model.normalize (basisNames xs) p :=
  SmallBasis.nestedExtensionOfPublication hist suffix s (owned prev).1
    (NestedAgreements.ctorArity_admits prev) (NestedAgreements.Certificate.toPublication cert prev sources)
    basis hread parsed accepted readings majors rolesNone

end VLean.TermAdmission
