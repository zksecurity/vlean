import Proof.Families.NestedCheckedInstall
import Proof.TermAdmission.PublicNestedModel
import Proof.TermAdmission.HistoryModel
import Proof.TermAdmission.HistoryNames
import Proof.Families.NestedPublicLookups
import Proof.Families.NestedFireComparands
import Proof.TermAdmission.Ownership
import Proof.Families.NestedCompilerHeads
import Proof.Families.FinishTables
import Proof.Families.StoredField

set_option autoImplicit false
namespace VLean.TermAdmission.NestedAgreements
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness

/-- An index of an entry or an auxiliary recursor published by the block. -/
def NewIdx (p : PublicBlock) (i : Nat) : Prop :=
  (∃ e ∈ p.original.entries, e.constant.index = i) ∨ ∃ a ∈ p.auxiliary, a.constant.index = i

theorem published_old_columns (p : PublicBlock) (B : Context) (roles : Roles) {i : Nat}
    (h : ¬NewIdx p i) :
    (p.published B roles).1.kind i = B.1.kind i ∧
    (p.published B roles).1.natOpClass i = B.1.natOpClass i ∧
    (p.published B roles).1.eliminator i = B.1.eliminator i ∧
    (p.published B roles).1.natAddress i = B.1.natAddress i ∧
    (p.published B roles).1.natCtorAddress i = B.1.natCtorAddress i ∧
    (p.published B roles).1.boolCtorAddress i = B.1.boolCtorAddress i ∧
    (p.published B roles).1.stringAddress i = B.1.stringAddress i ∧
    (p.published B roles).1.quotAddress i = B.1.quotAddress i ∧
    (p.published B roles).1.slotType i = B.1.slotType i ∧
    (p.published B roles).2.universeCount i = B.2.universeCount i ∧
    (p.published B roles).2.isInd i = B.2.isInd i := by
  have e1 : p.original.entries.find? (fun e => e.constant.index == i) = none := by
    rw [List.find?_eq_none]
    intro e he hit
    exact h (.inl ⟨e,he,beq_iff_eq.mp hit⟩)
  have e2 : p.auxiliary.find? (fun r => r.constant.index == i) = none := by
    rw [List.find?_eq_none]
    intro r hr hit
    exact h (.inr ⟨r,hr,beq_iff_eq.mp hit⟩)
  unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
  simp [e1,e2]


/-- A new index carries no reserved role: every pin column is empty. -/
theorem published_new_columns (p : PublicBlock) (B : Context) (roles : Roles)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none) {i : Nat}
    (h : NewIdx p i) :
    (p.published B roles).1.natOpClass i = 0 ∧
    (p.published B roles).1.natAddress i = false ∧
    (p.published B roles).1.natCtorAddress i = none ∧
    (p.published B roles).1.boolCtorAddress i = none ∧
    (p.published B roles).1.stringAddress i = none ∧
    (p.published B roles).1.quotAddress i = none := by
  by_cases ha : ∃ a ∈ p.auxiliary, a.constant.index = i
  · obtain ⟨a,hmem,hi⟩ := ha
    obtain ⟨r',hr'⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨a,hmem,by simpa using hi⟩ : (p.auxiliary.find? (fun r => r.constant.index == i)).isSome = true)
    unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
    simp [hr']
  · have e2 : p.auxiliary.find? (fun r => r.constant.index == i) = none := by
      rw [List.find?_eq_none]
      intro r hr hit
      exact ha ⟨r,hr,beq_iff_eq.mp hit⟩
    obtain ⟨e,he,hi⟩ : ∃ e ∈ p.original.entries, e.constant.index = i := h.resolve_right ha
    obtain ⟨e',he'⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨e,he,by simpa using hi⟩ : (p.original.entries.find? (fun x => x.constant.index == i)).isSome = true)
    have role := rolesNone e' (List.mem_of_find?_eq_some he')
    unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
    simp [e2,he',role]


theorem unique_of_nodup_map {α β : Type} (f : α → β) :
    ∀ (L : List α), (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y
  | [], _, x, hx, _, _, _ => nomatch hx
  | a :: L, nd, x, hx, y, hy, h => by
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with hxa | hxL <;> rcases List.mem_cons.mp hy with hya | hyL
    · exact hxa.trans hya.symm
    · subst hxa
      exact absurd (by rw [h]; exact List.mem_map_of_mem (f := f) hyL) nd.1
    · subst hya
      exact absurd (by rw [← h]; exact List.mem_map_of_mem (f := f) hxL) nd.1
    · exact unique_of_nodup_map f L nd.2 x hxL y hyL h

theorem id_facts {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    (p.original.entries.map (·.constant.index)).Nodup ∧
    (∀ a ∈ p.auxiliary, ∀ e ∈ p.original.entries, a.constant.index ≠ e.constant.index) ∧
    (p.auxiliary.map (·.constant.index)).Nodup := by
  have ids := cert.fresh.1
  have h1 := (List.nodup_append.mp ids).1
  obtain ⟨nd1,nd2,disj⟩ := List.nodup_append.mp h1
  refine ⟨nd1,?_,nd2⟩
  intro a ha e he eq
  exact disj _ (List.mem_map_of_mem (f := fun x : Entry => x.constant.index) he)
    _ (List.mem_map_of_mem (f := fun x : RecursorRecord => x.constant.index) ha) eq.symm

theorem published_kind_entry (p : PublicBlock) (B : Context) (roles : Roles)
    (nd : (p.original.entries.map (·.constant.index)).Nodup)
    (disj : ∀ a ∈ p.auxiliary, ∀ e ∈ p.original.entries, a.constant.index ≠ e.constant.index)
    {e : Entry} (he : e ∈ p.original.entries) :
    (p.published B roles).1.kind e.constant.index = e.kind := by
  have e2 : p.auxiliary.find? (fun r => r.constant.index == e.constant.index) = none := by
    rw [List.find?_eq_none]
    intro r hr hit
    exact disj r hr e he (beq_iff_eq.mp hit)
  obtain ⟨e',he'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨e,he,by simp⟩ : (p.original.entries.find? (fun x => x.constant.index == e.constant.index)).isSome = true)
  have mem := List.mem_of_find?_eq_some he'
  have idx : e'.constant.index = e.constant.index := by
    have := List.find?_some he'
    simpa using this
  have same : e' = e := unique_of_nodup_map (·.constant.index) _ nd e' mem e he idx
  subst same
  unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
  simp [e2,he']

theorem published_kind_aux (p : PublicBlock) (B : Context) (roles : Roles) {a : RecursorRecord}
    (ha : a ∈ p.auxiliary) :
    (p.published B roles).1.kind a.constant.index = .recursorSlot := by
  obtain ⟨r',hr'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨a,ha,by simp⟩ : (p.auxiliary.find? (fun r => r.constant.index == a.constant.index)).isSome = true)
  unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
  simp [hr']


theorem newIdx_fresh {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {i : Nat} (h : NewIdx p i) :
    Fresh c.before i := by
  have hit : i ∈ (p.original.entries.map (·.constant.index) ++
      p.auxiliary.map (·.constant.index)) ++ c.hidden := by
    rcases h with ⟨e,he,rfl⟩ | ⟨a,ha,rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  intro u t q ht
  exact (cert.fresh.2 _ (by simpa only [List.append_assoc] using hit)).2 u t q ht

theorem old_not_new {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) {i : Nat}
    (old : HasType c.before i) : ¬NewIdx p i := by
  intro hn
  obtain ⟨u,t,q,ht⟩ := old
  exact newIdx_fresh cert hn u t q ht

/-- A published type fact is an old one at an old index, or the index is new. -/
theorem published_type_split {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) (roles' : Roles)
    {i m : Nat} {t : Expr} {q : Nat}
    (h : (p.published (markPrivate c.before c.hidden) roles').1.constType i m t q) :
    (c.before.1.constType i m t q ∧ ¬NewIdx p i) ∨ NewIdx p i := by
  rcases (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate c.before c.hidden)
    roles' i m t q).mp h with h | h | h
  · exact .inl ⟨h,old_not_new cert ⟨m,t,q,h⟩⟩
  · obtain ⟨e,he,hi,_⟩ := h
    exact .inr (.inl ⟨e,he,hi⟩)
  · obtain ⟨a,ha,hi,_⟩ := h
    exact .inr (.inr ⟨a,ha,hi⟩)


/-- The environment half of the published agreements. -/
theorem environment_agreement {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (keep : Keeps E₀ E) (stored : StoredNested n E p) :
    EnvironmentAgreement (p.published (markPrivate c.before c.hidden) roles).1 n E := by
  let B := markPrivate c.before c.hidden
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i prov t k hk hpos hle ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · rw [(published_old_columns p B roles hnn).2.1] at hk
      exact old.environment.primitiveLookup i prov t k hk hpos hle hold
    · rw [(published_new_columns p B roles rolesNone hn).1] at hk
      omega
  · intro i prov t v hv ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · rw [(published_old_columns p B roles hnn).2.2.2.2.2.1] at hv
      exact old.environment.boolCtorLookup i prov t v hv hold
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.1] at hv
      cases hv
  · intro i prov t v hv ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · rw [(published_old_columns p B roles hnn).2.2.2.2.1] at hv
      exact old.environment.natCtorLookup i prov t v hv hold
    · rw [(published_new_columns p B roles rolesNone hn).2.2.1] at hv
      cases hv
  · intro i prov t hv ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · rw [(published_old_columns p B roles hnn).2.2.2.2.2.2.1] at hv
      exact old.environment.stringLookup i prov t hv hold
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.2.1] at hv
      cases hv
  · intro i arity prov pin ⟨hv,ht⟩
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · have cols := published_old_columns p B roles hnn
      rw [cols.2.2.2.2.2.2.1] at hv
      rw [cols.2.2.2.2.2.2.2.2.1] at hold
      exact old.environment.stringHead i arity prov pin ⟨hv,hold⟩
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.2.1] at hv
      cases hv
  · intro i prov t hv ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · rw [(published_old_columns p B roles hnn).2.2.2.1] at hv
      exact old.environment.natLookup i prov t hv hold
    · rw [(published_new_columns p B roles rolesNone hn).2.1] at hv
      cases hv
  · exact fun i m q t h => FamilySoundness.NestedPublicLookups.published_typeLookup keep stored
      (fun i m q t h => by
        obtain ⟨ci,hit,rest⟩ := old.environment.typeLookup i m q t h
        exact ⟨ci,hit,rest⟩) i m q t h
  · intro i m prov t v ht hv elig
    have hold : HasType c.before i := owners.constValue i v prov hv
    have hnn := old_not_new cert hold
    have cols := published_old_columns p B roles hnn
    rcases published_type_split cert roles ht with ⟨hty,_⟩ | hn
    · rw [cols.2.1,cols.2.2.1] at elig
      obtain ⟨cv,hint,hit⟩ := old.environment.definitionLookup i m prov t v hty hv elig
      exact ⟨cv,hint,keep _ _ hit⟩
    · exact absurd hn hnn


theorem kept_of_hasType {Γ : Context} {n : Names} {E₀ E : ConLeche.Env}
    (old : EnvironmentAgreement Γ.1 n E₀) (keep : Keeps E₀ E) {i : Nat} (h : HasType Γ i) :
    E.find? (n.constant i) = E₀.find? (n.constant i) := by
  obtain ⟨u,t,q,ht⟩ := h
  obtain ⟨ci,hit,_⟩ := old.typeLookup _ _ _ _ ht
  rw [hit]
  exact keep _ _ hit

theorem recursor_newIdx {p : PublicBlock} {x : RecursorRecord} (hx : x ∈ p.recursors) :
    NewIdx p x.constant.index := by
  unfold PublicBlock.recursors at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
    exact .inl ⟨⟨m.recursor,.recursor i,p.original.numUniverses + p.original.large.toNat⟩,
      List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩),rfl⟩
  · exact .inr ⟨x,hx,rfl⟩

theorem quotient_agreements {roles ann c p shadow layout aux after} {n : Names} {E₀ : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none)
    (old : Agreements c.before.1 c.before.2 n E₀) :
    QuotientLiftAgreement (p.published (markPrivate c.before c.hidden) roles).1 n ∧
    QuotientIndAgreement (p.published (markPrivate c.before c.hidden) roles).1 n := by
  let B := markPrivate c.before c.hidden
  refine ⟨⟨?_,?_⟩,⟨?_⟩⟩
  · rintro i prov ⟨hk,hq,ht⟩
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · have cols := published_old_columns p B roles hnn
      rw [cols.1] at hk
      rw [cols.2.2.2.2.2.2.2.1] at hq
      rw [cols.2.2.2.2.2.2.2.2.1] at hold
      exact old.quotientLift.liftLookup i prov ⟨hk,hq,hold⟩
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.2.2] at hq
      cases hq
  · rintro i prov ⟨hk,hq,ht⟩
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · have cols := published_old_columns p B roles hnn
      rw [cols.1] at hk
      rw [cols.2.2.2.2.2.2.2.1] at hq
      rw [cols.2.2.2.2.2.2.2.2.1] at hold
      exact old.quotientLift.mkLookup i prov ⟨hk,hq,hold⟩
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.2.2] at hq
      cases hq
  · intro i prov hk hq ht
    rcases published_type_split cert roles ht with ⟨hold,hnn⟩ | hn
    · have cols := published_old_columns p B roles hnn
      rw [cols.1] at hk
      rw [cols.2.2.2.2.2.2.2.1] at hq
      rw [cols.2.2.2.2.2.2.2.2.1] at hold
      exact old.quotientInd.indLookup i prov hk hq hold
    · rw [(published_new_columns p B roles rolesNone hn).2.2.2.2.2] at hq
      cases hq

theorem published_recK (p : PublicBlock) (before : Context) (roles : Roles) (r np q : Nat) :
    (p.published before roles).2.recK r np q ↔
      before.2.recK r np q ∨
      ∃ m ∈ p.original.members, m.recursor.index = r ∧ m.isK = true ∧ np = p.original.numParams := Iff.rfl

theorem recursorK_agreement {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before) (keep : Keeps E₀ E) :
    RecursorKAgreement (p.published (markPrivate c.before c.hidden) roles).1
      (p.published (markPrivate c.before c.hidden) roles).2 n E := by
  intro r pre i q np data hk cv ik rules hit
  rcases (published_recK p (markPrivate c.before c.hidden) roles r np q).mp hk with hk | ⟨m,hm,_,hK,_⟩
  · have hold : HasType c.before r := owners.recK r np q hk
    have hnn := old_not_new cert hold
    rcases (FamilySoundness.NestedPublicLookups.published_recData p (markPrivate c.before c.hidden) roles
      r pre i q).mp data with data | ⟨x,hx,hidx,_⟩
    · rw [kept_of_hasType old.environment keep hold] at hit
      exact old.recursorK r pre i q np data hk cv ik rules hit
    · exact absurd (hidx ▸ recursor_newIdx hx) hnn
  · have := (cert.originalNames m hm).2
    rw [this] at hK
    cases hK


theorem former_newIdx {p : PublicBlock} {m : Member} (hm : m ∈ p.original.members) :
    NewIdx p m.former.index := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  exact .inl ⟨⟨m.former,.former i,p.original.numUniverses⟩,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩)),rfl⟩

theorem ctor_newIdx {p : PublicBlock} {m : Member} {d : Constructor} (hm : m ∈ p.original.members)
    (hd : d ∈ m.ctors) : NewIdx p d.index := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  exact .inl ⟨⟨d.toConstant,.ctor i j,p.original.numUniverses⟩,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map.mpr
        ⟨(d,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩)),rfl⟩

/-- The published constructor facts come only from the block when they concern its constructors. -/
theorem recursor_lookups {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (keep : Keeps E₀ E) (stored : StoredNested n E p)
    (unique : ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ m' ∈ p.original.members, ∀ d' ∈ m'.ctors,
      d.index = d'.index → d = d') :
    let A := p.published (markPrivate c.before c.hidden) roles
    (∀ r pre i q, A.1.kind r = .recursorSlot → A.1.recData r pre i q →
      ∃ cv isK rules, E.find? (n.constant r) = some (.recInfo cv (pre + i) pre isK rules)) ∧
    (∀ k c' j np nf q, A.1.kind k = .ctorSlot → A.2.toDeclarations.ctorOf k c' j →
      A.2.toDeclarations.ctorData k np nf q →
      ∃ cv nf', E.find? (n.constant k) = some (.ctorInfo cv np nf' (n.constant c'))) ∧
    (∀ k c' j, A.2.toDeclarations.ctorOf k c' j →
      ∃ cv caps, E.find? (n.constant c') = some (.indInfo cv caps)) := by
  intro A
  let B := markPrivate c.before c.hidden
  refine ⟨?_,?_,?_⟩
  · intro r pre i q hk data
    rcases (FamilySoundness.NestedPublicLookups.published_recData p B roles r pre i q).mp data with
      data | data
    · have hold : HasType c.before r := owners.recData r pre i q data
      have cols := published_old_columns p B roles (old_not_new cert hold)
      obtain ⟨cv,isK,rules,hit⟩ := old.recursor.recLookup r pre i q (cols.1 ▸ hk) data
      exact ⟨cv,isK,rules,keep _ _ hit⟩
    · exact FamilySoundness.NestedPublicLookups.recData_new stored data
  · intro k c' j np nf q hk link data
    rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k c' j).mp link with
      link | ⟨m,hm,d,hd,rfl,rfl⟩
    · have hold : HasType c.before k := (owners.ctorOf k c' j link).1
      have cols := published_old_columns p B roles (old_not_new cert hold)
      rcases (FamilySoundness.NestedPublicLookups.published_ctorData p B roles k np nf q).mp data with
        data | ⟨m,hm,d,hd,hidx,_⟩
      · obtain ⟨cv,nf',hit⟩ := old.recursor.ctorLookup k c' j np nf q (cols.1 ▸ hk) link data
        exact ⟨cv,nf',keep _ _ hit⟩
      · exact absurd (hidx ▸ ctor_newIdx hm hd) (old_not_new cert hold)
    · obtain ⟨cv,hit⟩ := FamilySoundness.NestedPublicLookups.ctor_new stored unique ⟨m,hm,d,hd,rfl,rfl⟩ (by
        rcases (FamilySoundness.NestedPublicLookups.published_ctorData p B roles d.index np nf q).mp data with
          data | data
        · exact absurd (ctor_newIdx hm (List.mem_of_getElem? hd)) (old_not_new cert (owners.ctorData _ _ _ _ data))
        · exact data)
      exact ⟨cv,nf,hit⟩
  · intro k c' j link
    rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k c' j).mp link with
      link | ⟨m,hm,d,hd,rfl,rfl⟩
    · obtain ⟨cv,caps,hit⟩ := old.recursor.familyLookup k c' j link
      exact ⟨cv,caps,keep _ _ hit⟩
    · obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
      obtain ⟨cv,caps,hit,_⟩ := stored.formers i m hi
      exact ⟨cv,caps,hit⟩


/-! ## Constructor and family levels agree -/

/-- Every constructor link relates two types published at the same universe arity. -/
def CtorArity (Γ : Context) : Prop :=
  ∀ k c j, Γ.2.ctorOf k c j → ∃ m t₁ t₂ q₁ q₂, Γ.1.constType k m t₁ q₁ ∧ Γ.1.constType c m t₂ q₂

theorem ctorArity_publish {Γ : Context} (old : CtorArity Γ) (i ar : Nat) (t : Expr) (value : Option Expr)
    (k : SlotKind) (op : Nat) (eager elim : Bool) (sp : Option StringPin) (qp : Option QuotPin) :
    CtorArity (publish Γ i ar t value k op eager elim sp qp) := by
  intro k' c j h
  obtain ⟨m,t₁,t₂,q₁,q₂,h₁,h₂⟩ := old k' c j h
  exact ⟨m,t₁,t₂,q₁,q₂,.inl h₁,.inl h₂⟩

theorem block_ctorArity (b : Block) {m : Member} {d : Constructor} (hm : m ∈ b.members) (hd : d ∈ m.ctors) :
    (∃ e ∈ b.entries, e.constant.index = d.index ∧ e.universes = b.numUniverses ∧ e.constant.type = d.type) ∧
    (∃ e ∈ b.entries, e.constant.index = m.former.index ∧ e.universes = b.numUniverses ∧
      e.constant.type = m.former.type) := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  refine ⟨⟨⟨d.toConstant,.ctor i j,b.numUniverses⟩,?_,rfl,rfl,rfl⟩,
    ⟨⟨m.former,.former i,b.numUniverses⟩,?_,rfl,rfl,rfl⟩⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map.mpr
        ⟨(d,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩))

theorem ctorArity_family {Γ : Context} (old : CtorArity Γ) (roles : Roles) (b : Block) :
    CtorArity (published roles Γ b) := by
  intro k c j h
  rcases h with h | ⟨m,hm,d,hd,rfl,rfl⟩
  · obtain ⟨m,t₁,t₂,q₁,q₂,h₁,h₂⟩ := old k c j h
    exact ⟨m,t₁,t₂,q₁,q₂,.inl h₁,.inl h₂⟩
  · obtain ⟨⟨e₁,he₁,i₁,u₁,t₁⟩,⟨e₂,he₂,i₂,u₂,t₂⟩⟩ := block_ctorArity b hm (List.mem_of_getElem? hd)
    exact ⟨b.numUniverses,_,_,0,0,.inr ⟨e₁,he₁,i₁,u₁,t₁⟩,.inr ⟨e₂,he₂,i₂,u₂,t₂⟩⟩

theorem ctorArity_nested {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) (old : CtorArity c.before) :
    CtorArity after := by
  rw [cert.publication]
  intro k c' j h
  rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p (markPrivate c.before c.hidden) roles
    k c' j).mp h with h | ⟨m,hm,d,hd,rfl,rfl⟩
  · obtain ⟨m,t₁,t₂,q₁,q₂,h₁,h₂⟩ := old k c' j h
    exact ⟨m,t₁,t₂,q₁,q₂,
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate c.before c.hidden) roles
        _ _ _ _).mpr (.inl h₁),
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate c.before c.hidden) roles
        _ _ _ _).mpr (.inl h₂)⟩
  · obtain ⟨⟨e₁,he₁,i₁,u₁,t₁⟩,⟨e₂,he₂,i₂,u₂,t₂⟩⟩ := block_ctorArity p.original hm (List.mem_of_getElem? hd)
    exact ⟨p.original.numUniverses,_,_,0,0,
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate c.before c.hidden) roles
        _ _ _ _).mpr (.inr (.inl ⟨e₁,he₁,i₁,u₁,t₁⟩)),
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate c.before c.hidden) roles
        _ _ _ _).mpr (.inr (.inl ⟨e₂,he₂,i₂,u₂,t₂⟩))⟩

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
  | nested _ _ _ _ _ step ih => exact ctorArity_nested step ih


/-- Every non-plain rule of an installed recursor of the block records as many levels as the family
its constructor concludes in: the constructor stored at the rule's key has that family as parent. -/
def FireLevels (n : Names) (E : ConLeche.Env) (p : PublicBlock) : Prop :=
  ∀ x ∈ p.recursors, ∀ cv mi rp ik rs, E.find? (n.constant x.constant.index) =
      some (.recInfo cv mi rp ik rs) →
    ∀ rl ∈ rs, ∀ lvls, ((∃ pins, rl.fire = .nested lvls pins) ∨ rl.fire = .levels lvls) →
      ∀ cvC np nf C, E.find? rl.ctor = some (.ctorInfo cvC np nf C) →
        ∀ cvT caps, E.find? C = some (.indInfo cvT caps) → lvls.length = cvT.levelParams.length

theorem ctorOf_levels {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (keep : Keeps E₀ E) (stored : StoredNested n E p)
    (arity : CtorArity c.before) {k c' ord : Nat}
    (link : (p.published (markPrivate c.before c.hidden) roles).2.ctorOf k c' ord)
    {cvC cvT : ConLeche.ConstantVal} {np nf : Nat} {par : ConLeche.Name} {caps : ConLeche.IndCaps}
    (hC : E.find? (n.constant k) = some (.ctorInfo cvC np nf par))
    (hT : E.find? (n.constant c') = some (.indInfo cvT caps)) :
    cvC.levelParams.length = cvT.levelParams.length := by
  have arityA : CtorArity (p.published (markPrivate c.before c.hidden) roles) :=
    cert.publication ▸ ctorArity_nested cert arity
  obtain ⟨m,t₁,t₂,q₁,q₂,h₁,h₂⟩ := arityA k c' ord link
  have lookup := FamilySoundness.NestedPublicLookups.published_typeLookup (roles := roles) keep stored
    (fun i m q t h => old.environment.typeLookup i m q t h)
  obtain ⟨ci₁,hit₁,len₁,-⟩ := lookup k m q₁ t₁ h₁
  obtain ⟨ci₂,hit₂,len₂,-⟩ := lookup c' m q₂ t₂ h₂
  rw [hC] at hit₁
  rw [hT] at hit₂
  obtain rfl := Option.some.inj hit₁
  obtain rfl := Option.some.inj hit₂
  exact len₁.trans len₂.symm


theorem item_agreement {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (keep : Keeps E₀ E) (stored : StoredNested n E p) (arity : CtorArity c.before)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (keys : ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup) (fire : FireLevels n E p) :
    let A := p.published (markPrivate c.before c.hidden) roles
    ∀ r j f k rhs cv mi rp ik rs, A.2.recItem r j f k rhs →
      E.find? (n.constant r) = some (.recInfo cv mi rp ik rs) →
      ∃ rl, rs.find? (fun item => item.ctor == n.constant k) = some rl ∧ rl.nfields = f ∧
        rl.rhs = term (declarationNames n cv.levelParams) id rhs ∧
        ∀ c' ord cvC np nf cvT caps, A.2.ctorOf k c' ord →
          E.find? (n.constant k) = some (.ctorInfo cvC np nf (n.constant c')) →
          E.find? (n.constant c') = some (.indInfo cvT caps) →
          ∀ us args, (ConLeche.recFireComparands rl np cv.levelParams us cvC.levelParams args rp).1.length =
            cvT.levelParams.length := by
  intro A r j f k rhs cv mi rp ik rs h hit
  let B := markPrivate c.before c.hidden
  rcases (FamilySoundness.NestedPublicLookups.published_recItem p B roles r j f k rhs).mp h with
    h | h
  · obtain ⟨hr,hk⟩ := owners.recItem r j f k rhs h
    rw [kept_of_hasType old.environment keep hr] at hit
    obtain ⟨rl,first,fields,body,levels⟩ := old.recursor.itemLookup r j f k rhs cv mi rp ik rs h hit
    refine ⟨rl,first,fields,body,?_⟩
    intro c' ord cvC np nf cvT caps link hC hT
    rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k c' ord).mp link with
      link | ⟨m,hm,d,hd,-,rfl⟩
    · have hc' : HasType c.before c' := (owners.ctorOf k c' ord link).2
      rw [kept_of_hasType old.environment keep hk] at hC
      rw [kept_of_hasType old.environment keep hc'] at hT
      exact levels c' ord cvC np nf cvT caps link hC hT
    · exact absurd (ctor_newIdx hm (List.mem_of_getElem? hd)) (old_not_new cert hk)
  · obtain ⟨rl,first,fields,body⟩ := FamilySoundness.NestedPublicLookups.recItem_new stored inj keys h hit
    refine ⟨rl,first,fields,body,?_⟩
    intro c' ord cvC np nf cvT caps link hC hT us args
    obtain ⟨x,hx,item,hitem,hxi,-,hk,-⟩ := h
    have hrl := List.mem_of_find?_eq_some first
    have hctor : rl.ctor = n.constant k := by simpa using List.find?_some first
    cases hf : rl.fire with
    | plain =>
      have hlen := ctorOf_levels cert old keep stored arity link hC hT
      rw [← hlen]
      simp [ConLeche.recFireComparands,hf]
    | nested lvls pins =>
      have := fire x hx cv mi rp ik rs (hxi ▸ hit) rl hrl lvls (.inl ⟨pins,hf⟩) cvC np nf _
        (hctor ▸ hC) cvT caps hT
      simp [ConLeche.recFireComparands,hf,this]
    | levels lvls =>
      have := fire x hx cv mi rp ik rs (hxi ▸ hit) rl hrl lvls (.inr hf) cvC np nf _
        (hctor ▸ hC) cvT caps hT
      simp [ConLeche.recFireComparands,hf,this]


/-! ## Projection tables of the installed block -/

theorem blockTables_sublist (sh : ConLeche.BlockShape) :
    ∀ (ms : List ConLeche.MemberShape) (Q : List ConLeche.ProjTable), ConLeche.blockTables sh ms = some Q →
      (Q.map (·.structName)).Sublist (ms.map (·.declared.name))
  | [], Q, h => by
    simp only [ConLeche.blockTables,Option.some.injEq] at h
    subst h; exact .slnil
  | m :: rest, Q, h => by
    unfold ConLeche.blockTables at h
    cases hc : m.structCtor? with
    | none =>
      rw [hc] at h
      exact (blockTables_sublist sh rest Q h).cons _
    | some c =>
      rw [hc] at h
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
      obtain ⟨bodies,hb,Q',hQ',rfl⟩ := h
      exact (blockTables_sublist sh rest Q' hQ').cons_cons _

theorem blockTables_mem (sh : ConLeche.BlockShape) :
    ∀ (ms : List ConLeche.MemberShape) (Q : List ConLeche.ProjTable), ConLeche.blockTables sh ms = some Q →
      ∀ m ∈ ms, ∀ c, m.structCtor? = some c →
        ∃ bodies, ConLeche.structProjBodies m.declared.name sh.nP c.2 c.1.type = some bodies ∧
          (⟨m.declared.name,sh.lps,sh.nP,c.1.name,c.2,bodies⟩ : ConLeche.ProjTable) ∈ Q
  | [], Q, h, m, hm, _, _ => nomatch hm
  | m' :: rest, Q, h, m, hm, c, hc => by
    unfold ConLeche.blockTables at h
    cases hc' : m'.structCtor? with
    | none =>
      rw [hc'] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hc] at hc'; cases hc'
      · exact blockTables_mem sh rest Q h m hm c hc
    | some c' =>
      rw [hc'] at h
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
      obtain ⟨bodies,hb,Q',hQ',rfl⟩ := h
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hc] at hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨bodies,hb,List.mem_cons_self ..⟩
      · obtain ⟨b,hb',mem⟩ := blockTables_mem sh rest Q' hQ' m hm c hc
        exact ⟨b,hb',List.mem_cons_of_mem _ mem⟩


/-- An accepted block reads its projection tables. -/
theorem blockRun_tables {env env₂ : ConLeche.Env} {block : List ConLeche.ConstantInfo} {p₀ : ConLeche.BlockShape}
    (hd : ∀ m ∈ p₀.members, m.declared = m.cvT) (h : ConLeche.Semantics.BlockRun env block p₀ env₂) :
    ∃ Q, ConLeche.blockTables p₀ p₀.members = some Q := by
  obtain ⟨ms, hms, -, -, hR⟩ := h
  obtain ⟨-, -, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out,
    Q, hInd, -, -, hcls, -, -, hraw, -, hRec, hK, hS, hQ₁, -, hfin⟩ := hR
  obtain ⟨e₁, e₂⟩ := ConLeche.blockInstall_reduced hd hms
  obtain ⟨hmem⟩ : PLift (p₁.members = ms) := ⟨ConLeche.checkBlockInds_members hInd⟩
  have hlps : p₁.lps = ({ p₀ with members := ms } : ConLeche.BlockShape).lps := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hInd
    rw [hq]
    rfl
  have hnP : p₁.nP = ({ p₀ with members := ms } : ConLeche.BlockShape).nP := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hInd
    rw [hq]
    rfl
  have hQ : ConLeche.blockTables p₁ p₁.members = ConLeche.blockTables p₀ p₀.members := by
    rw [← e₂, hmem]
    exact ConLeche.blockTables_congr hnP hlps rfl rfl rfl
  exact ⟨Q, by rw [← hQ]; exact hQ₁⟩


open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.FamilySoundness.NestedCheckedInstall (Aligned)

/-- What the accepted installation of the block's public stream says about its shape: the reading,
its alignment with the public block, the pushed environment and its projection tables. -/
structure Installed (n : Names) (E₀ E : ConLeche.Env) (p : PublicBlock) (shape : ConLeche.BlockShape) : Prop where
  read : ConLeche.readBlock p.original.numParams (records p n) = .ok shape
  al : Aligned p n shape
  pushes : E = E₀.pushDelta (ConLeche.blockConstants shape)
    ((ConLeche.blockTables shape shape.members).getD [])
  tables : ∃ Q, ConLeche.blockTables shape shape.members = some Q
  inj : ∀ i j, n.constant i = n.constant j → i = j
  formerNodup : (p.original.members.map (·.former.index)).Nodup
  /-- the readings of the recogniser that the stream does not determine, as premises -/
  nIdx : shape.members.map (·.nIdx) = p.original.members.map (·.numIndices)
  recursive : ConLeche.blockIsRec shape = p.original.recursive
  constNames : ((ConLeche.blockConstants shape).map (·.name)).Nodup
  wf : ConLeche.EnvWF E
  /-- the block's accepted run -/
  run : ConLeche.Semantics.BlockRun E₀ (records p n) shape E
  /-- each recursor is stored with the rules the install computes -/
  fires : ∀ rc ∈ shape.recs, E.find? rc.cvR.name =
    some (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc })))
  /-- the accepted rule reads of each stored recursor -/
  reads : ∀ rc ∈ shape.recs, ConLeche.RecReads E.find?
    (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc })))

theorem Installed.memberNames_nodup {n E₀ E p shape} (h : Installed n E₀ E p shape) :
    (shape.members.map (·.declared.name)).Nodup := by
  have decl := ConLeche.readBlock_declared h.read
  have : shape.members.map (·.declared.name) = shape.memberNames := by
    simp only [ConLeche.BlockShape.memberNames]
    exact List.map_congr_left fun ms hms => by rw [decl ms hms]
  rw [this,h.al.names]
  have : ((p.original.members.map (·.former.index)).map n.constant).Nodup :=
    List.Pairwise.map n.constant (fun a b hab e => hab (h.inj _ _ e)) h.formerNodup
  simpa [List.map_map,Function.comp_def] using this

theorem Installed.table {n E₀ E p shape} (h : Installed n E₀ E p shape) (stored : StoredNested n E p)
    {m : Member} (hm : m ∈ p.original.members) (zero : m.numIndices = 0) {d : Constructor}
    (one : m.ctors = [d]) :
    ∃ t, E.findTable? (n.constant m.former.index) = some t ∧ t.structName = n.constant m.former.index ∧
      t.ctor = n.constant d.index ∧ t.numParams = p.original.numParams ∧ t.numFields = d.numFields ∧
      t.levelParams = familyFormals p.original.numUniverses ∧
      ConLeche.structProjBodies t.structName t.numParams t.numFields
        (d.translate n (familyFormals p.original.numUniverses)).type = some t.bodies := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨ms,hms,hdecl,hcvT,hctors⟩ := h.al.members i m hi
  obtain ⟨Q,hQ⟩ := h.tables
  -- the member's index count
  have nIdx : ms.nIdx = 0 := by
    have := congrArg (fun l => l[i]?) h.nIdx
    simp only [List.getElem?_map,hms,hi,Option.map_some] at this
    rw [zero] at this
    exact Option.some.inj this
  let c₀ : ConLeche.ConstantVal × Nat :=
    (d.translate n (familyFormals p.original.numUniverses),d.numFields)
  have hc : ms.structCtor? = some c₀ := by
    unfold ConLeche.MemberShape.structCtor?
    rw [hctors,one]
    simp [nIdx,c₀]
  obtain ⟨bodies,hb,mem⟩ := blockTables_mem shape shape.members Q hQ ms (List.mem_of_getElem? hms) c₀ hc
  have named : ms.declared.name = n.constant m.former.index := by rw [hdecl]; rfl
  have lps : shape.lps = familyFormals p.original.numUniverses := by
    have all := ConLeche.readBlock_inv h.read
    have := all.2.2.2.1 ms (List.mem_of_getElem? hms)
    rw [← this,hcvT,hdecl]; rfl
  refine ⟨⟨ms.declared.name,shape.lps,shape.nP,c₀.1.name,c₀.2,bodies⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · -- found in the pushed tables
    have stored' : E.find? (n.constant m.former.index) ≠ none := by
      obtain ⟨cv,caps,hit,_⟩ := stored.formers i m hi
      rw [hit]; simp
    unfold ConLeche.Env.findTable?
    have isSome : (E.find? (n.constant m.former.index)).isSome = true := by
      obtain ⟨cv,caps,hit,_⟩ := stored.formers i m hi
      rw [hit]; rfl
    rw [ite_eq_left isSome,h.pushes]
    simp only [hQ,Option.getD_some,ConLeche.Env.pushDelta]
    rw [List.find?_append]
    obtain ⟨t',ht'⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨_,List.mem_reverse.mpr mem,by simp [named]⟩ :
        (Q.reverse.find? (fun t => t.structName == n.constant m.former.index)).isSome = true)
    have mem' := List.mem_reverse.mp (List.mem_of_find?_eq_some ht')
    have nm : t'.structName = n.constant m.former.index := by simpa using List.find?_some ht'
    have nd : (Q.map (·.structName)).Nodup :=
      (blockTables_sublist shape shape.members Q hQ).nodup h.memberNames_nodup
    have same := unique_of_nodup_map (·.structName) Q nd t' mem' _ mem (by simpa [named] using nm)
    rw [ht',same]
    rfl
  · exact named
  · rfl
  · exact h.al.nP
  · rfl
  · exact lps
  · simpa [named,h.al.nP,c₀] using hb


theorem published_universeCount_entry (p : PublicBlock) (B : Context) (roles : Roles)
    (nd : (p.original.entries.map (·.constant.index)).Nodup)
    (disj : ∀ a ∈ p.auxiliary, ∀ e ∈ p.original.entries, a.constant.index ≠ e.constant.index)
    {e : Entry} (he : e ∈ p.original.entries) :
    (p.published B roles).2.universeCount e.constant.index = e.universes := by
  have e2 : p.auxiliary.find? (fun r => r.constant.index == e.constant.index) = none := by
    rw [List.find?_eq_none]
    intro r hr hit
    exact disj r hr e he (beq_iff_eq.mp hit)
  obtain ⟨e',he'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨e,he,by simp⟩ : (p.original.entries.find? (fun x => x.constant.index == e.constant.index)).isSome = true)
  have mem := List.mem_of_find?_eq_some he'
  have idx : e'.constant.index = e.constant.index := by
    have := List.find?_some he'
    simpa using this
  have same : e' = e := unique_of_nodup_map (·.constant.index) _ nd e' mem e he idx
  subst same
  unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
  simp [e2,he']

theorem published_indData (p : PublicBlock) (before : Context) (roles : Roles) (c np ni nc r : Nat) :
    (p.published before roles).2.indData c np ni nc r ↔
      before.2.indData c np ni nc r ∨
      ∃ m ∈ p.original.members, m.former.index = c ∧ np = p.original.numParams ∧ ni = m.numIndices ∧
        nc = m.ctors.length ∧ r = p.original.recursive.toNat := Iff.rfl


theorem Installed.table_names {n E₀ E p shape} (h : Installed n E₀ E p shape) {Q : List ConLeche.ProjTable}
    (hQ : ConLeche.blockTables shape shape.members = some Q) :
    ∀ t ∈ Q, ∃ m ∈ p.original.members, t.structName = n.constant m.former.index := by
  intro t ht
  have mem := (blockTables_sublist shape shape.members Q hQ).subset (List.mem_map_of_mem (f := (·.structName)) ht)
  obtain ⟨ms,hms,hn⟩ := List.mem_map.mp mem
  have decl := ConLeche.readBlock_declared h.read
  have names : ms.declared.name ∈ p.original.members.map fun m => n.constant m.former.index := by
    rw [← h.al.names]
    exact List.mem_map.mpr ⟨ms,hms,by rw [decl ms hms]⟩
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp names
  exact ⟨m,hm,hn.symm.trans eq.symm⟩

theorem Installed.table_kept {n E₀ E p shape} (h : Installed n E₀ E p shape) {i : Nat}
    (hnn : ¬NewIdx p i) (kept : E.find? (n.constant i) = E₀.find? (n.constant i)) :
    E.findTable? (n.constant i) = E₀.findTable? (n.constant i) := by
  obtain ⟨Q,hQ⟩ := h.tables
  have outside : ∀ t ∈ Q, t.structName ≠ n.constant i := by
    intro t ht eq
    obtain ⟨m,hm,nm⟩ := h.table_names hQ t ht
    have := h.inj _ _ (eq.symm.trans nm)
    exact hnn (this ▸ former_newIdx hm)
  unfold ConLeche.Env.findTable?
  rw [kept]
  by_cases some : (E₀.find? (n.constant i)).isSome = true
  · rw [ite_eq_left some,ite_eq_left some,h.pushes]
    simp only [hQ,Option.getD_some,ConLeche.Env.pushDelta]
    rw [List.find?_append]
    have none : Q.reverse.find? (fun t => t.structName == n.constant i) = none := by
      rw [List.find?_eq_none]
      intro t ht eq
      exact outside t (List.mem_reverse.mp ht) (by simpa using eq)
    rw [none]
    rfl
  · rw [ite_eq_right some,ite_eq_right some]


theorem ctor_unique {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) :
    ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ m' ∈ p.original.members, ∀ d' ∈ m'.ctors,
      d.index = d'.index → d = d' ∧ m = m' := by
  intro m hm d hd m' hm' d' hd' eq
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  obtain ⟨i',hi'⟩ := List.getElem?_of_mem hm'
  obtain ⟨j',hj'⟩ := List.getElem?_of_mem hd'
  let e : Entry := ⟨d.toConstant,.ctor i j,p.original.numUniverses⟩
  let e' : Entry := ⟨d'.toConstant,.ctor i' j',p.original.numUniverses⟩
  have mem {m : Member} {d : Constructor} {i j : Nat} (hi : p.original.members[i]? = some m) (hj : m.ctors[j]? = some d) :
      (⟨d.toConstant,.ctor i j,p.original.numUniverses⟩ : Entry) ∈ p.original.entries :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,List.mem_map.mpr
        ⟨(d,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩))
  have same : e = e' := unique_of_nodup_map (·.constant.index) _ (id_facts cert).1 e (mem hi hj) e' (mem hi' hj') eq
  have pos : Position.ctor i j = Position.ctor i' j' := congrArg Entry.position same
  simp only [Position.ctor.injEq] at pos
  obtain ⟨rfl,rfl⟩ := pos
  obtain rfl := Option.some.inj (hi.symm.trans hi')
  obtain rfl := Option.some.inj (hj.symm.trans hj')
  exact ⟨rfl,rfl⟩


theorem Installed.pushed_find {n E₀ E p shape} (h : Installed n E₀ E p shape) {ci : ConLeche.ConstantInfo}
    (hci : ci ∈ ConLeche.blockConstants shape) : E.find? ci.name = some ci := by
  rw [h.pushes]
  exact VLean.FamilySoundness.NestedCheckedInstall.find?_pushDelta_self h.constNames hci

/-- The constructors of a certified block are stored exactly as the recogniser read them. -/
theorem Installed.ctor_hit {n E₀ E p shape} (h : Installed n E₀ E p shape) {m : Member} {d : Constructor}
    (hm : m ∈ p.original.members) (hd : d ∈ m.ctors) :
    E.find? (n.constant d.index) = some (.ctorInfo (d.toConstant.translate n (familyFormals p.original.numUniverses))
      p.original.numParams d.numFields (n.constant m.former.index)) := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  obtain ⟨ms,hms,hdecl,hcvT,hctors⟩ := h.al.members i m hi
  have hcj : ms.ctors[j]? = some (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields) := by
    rw [hctors]; simp [hj]
  have mem : ConLeche.ConstantInfo.ctorInfo (d.toConstant.translate n (familyFormals p.original.numUniverses))
      shape.nP d.numFields ms.cvT.name ∈ ConLeche.blockConstants shape := by
    unfold ConLeche.blockConstants
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    unfold ConLeche.blockCtors ConLeche.BlockShape.ctorGroups
    refine List.mem_flatMap.mpr ⟨(ms.cvT.name,ms.ctors),List.mem_map.mpr ⟨ms,List.mem_of_getElem? hms,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? hcj,rfl⟩
  have hit := h.pushed_find mem
  have pname : ms.cvT.name = n.constant m.former.index := by rw [hcvT,hdecl]; rfl
  rw [pname,h.al.nP] at hit
  exact hit

/-- The formers likewise, with their recorded capabilities. -/
theorem Installed.former_hit {n E₀ E p shape} (h : Installed n E₀ E p shape) {i : Nat} {m : Member}
    (hi : p.original.members[i]? = some m) :
    ∃ ms, shape.members[i]? = some ms ∧ ms.declared = m.former.translate n (familyFormals p.original.numUniverses) ∧
      E.find? (n.constant m.former.index) =
        some (.indInfo ms.declared (ConLeche.blockCapsAt shape i (ConLeche.blockIsRec shape))) := by
  obtain ⟨ms,hms,hdecl,hcvT,hctors⟩ := h.al.members i m hi
  have mem : ConLeche.ConstantInfo.indInfo ms.declared (ConLeche.blockCapsAt shape i (ConLeche.blockIsRec shape)) ∈
      ConLeche.blockConstants shape := by
    unfold ConLeche.blockConstants
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    unfold ConLeche.blockFormers
    refine List.mem_map.mpr ⟨(ms.declared,i),?_,rfl⟩
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hms])
  have hit := h.pushed_find mem
  refine ⟨ms,hms,hdecl,?_⟩
  have named : ms.declared.name = n.constant m.former.index := by rw [hdecl]; rfl
  rw [← named]
  exact hit


theorem blockCapsAt_eta {shape : ConLeche.BlockShape} {i : Nat} {ms : ConLeche.MemberShape} {isRec : Bool}
    (hget : shape.members[i]? = some ms) :
    (ConLeche.blockCapsAt shape i isRec).eta = (ms.nIdx == 0 && ms.ctors.length == 1 && !isRec) := by
  have hd : shape.members.getD i default = ms := by
    simp [List.getD_eq_getElem?_getD,hget]
  unfold ConLeche.blockCapsAt
  rw [hd]
  split
  · next c hc => simp [hc]
  · next cs nIdx hne =>
    have : ms.ctors.length ≠ 1 := by
      intro h
      obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp h
      exact hne c hc
    simp [this]

/-- A new unindexed single-constructor published family is a member of the block with that
constructor. -/
theorem new_proj_providers {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) (owners : OwnersTyped c.before)
    (formerNodup : (p.original.members.map (·.former.index)).Nodup)
    {c' k np nf q rf : Nat}
    (ind : (p.published (markPrivate c.before c.hidden) roles).2.indData c' np 0 1 rf)
    (link : (p.published (markPrivate c.before c.hidden) roles).2.ctorOf k c' 0)
    (data : (p.published (markPrivate c.before c.hidden) roles).2.ctorData k np nf q)
    (fresh : ¬HasType c.before c') :
    ∃ m ∈ p.original.members, ∃ d, m.ctors = [d] ∧ c' = m.former.index ∧ k = d.index ∧
      np = p.original.numParams ∧ nf = d.numFields ∧ rf = p.original.recursive.toNat ∧ m.numIndices = 0 := by
  let B := markPrivate c.before c.hidden
  rcases (published_indData p B roles c' np 0 1 rf).mp ind with ind | ⟨m,hm,rfl,rfl,zero,one,rflag⟩
  · exact absurd (owners.indData _ _ _ _ _ ind) fresh
  obtain ⟨d,list⟩ := List.length_eq_one_iff.mp one.symm
  rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k m.former.index 0).mp link with
    link | ⟨m',hm',d',hd',ceq,rfl⟩
  · exact absurd (owners.ctorOf _ _ _ link).2 fresh
  have mm : m' = m := unique_of_nodup_map (·.former.index) _ formerNodup m' hm' m hm ceq
  subst mm
  have dd : d' = d := by simpa [list] using hd'.symm
  subst dd
  rcases (FamilySoundness.NestedPublicLookups.published_ctorData p B roles d'.index p.original.numParams nf q).mp data with
    data | ⟨m'',hm'',d'',hd'',hk,-,rfl⟩
  · exact absurd (ctor_newIdx hm (by simp [list])) (old_not_new cert (owners.ctorData _ _ _ _ data))
  · obtain ⟨rfl,_⟩ := ctor_unique cert m'' hm'' d'' hd'' m' hm d' (by simp [list]) hk
    exact ⟨m',hm,_,list,rfl,rfl,rfl,rfl,rflag,zero.symm⟩


theorem Installed.nIdx_at {n E₀ E p shape} (h : Installed n E₀ E p shape) {i : Nat} {ms : ConLeche.MemberShape}
    {m : Member} (hms : shape.members[i]? = some ms) (hi : p.original.members[i]? = some m) :
    ms.nIdx = m.numIndices := by
  have := congrArg (fun l => l[i]?) h.nIdx
  simp only [List.getElem?_map,hms,hi,Option.map_some] at this
  exact Option.some.inj this

theorem former_entry {p : PublicBlock} {m : Member} (hm : m ∈ p.original.members) :
    ∃ e ∈ p.original.entries, e.constant.index = m.former.index ∧ e.universes = p.original.numUniverses := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  exact ⟨⟨m.former,.former i,p.original.numUniverses⟩,List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩)),rfl,rfl⟩

theorem spine_of_cert {roles ann c p shadow layout aux after} {n : Names}
    (cert : Certificate roles ann c p shadow layout aux after) {m : Member} {d : Constructor}
    (hm : m ∈ p.original.members) (hd : d ∈ m.ctors) :
    ((d.toConstant.translate n (familyFormals p.original.numUniverses)).type.stripPis
      (p.original.numParams + d.numFields)).isSome = true := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  have head := cert.originalCtor_head hi hj
  obtain ⟨T,hT,-⟩ := Option.bind_eq_some_iff.mp head
  obtain ⟨bs,hbs⟩ := stripPis_term (declarationNames n (familyFormals p.original.numUniverses)) _ _ _ hT
  change (ConLeche.Expr.stripPis (p.original.numParams + d.numFields)
    (term (declarationNames n (familyFormals p.original.numUniverses)) id d.type)).isSome = true
  rw [hbs]; rfl

/-- The old facts behind an old index of a published constructor family. -/
theorem old_proj_facts {roles ann c p shadow layout aux after}
    (cert : Certificate roles ann c p shadow layout aux after) (owners : OwnersTyped c.before)
    {c' k np nf q rf : Nat} (hold : HasType c.before c')
    (ind : (p.published (markPrivate c.before c.hidden) roles).2.indData c' np 0 1 rf)
    (link : (p.published (markPrivate c.before c.hidden) roles).2.ctorOf k c' 0)
    (data : (p.published (markPrivate c.before c.hidden) roles).2.ctorData k np nf q) :
    c.before.2.indData c' np 0 1 rf ∧ c.before.2.ctorOf k c' 0 ∧ c.before.2.ctorData k np nf q := by
  let B := markPrivate c.before c.hidden
  have hnn := old_not_new cert hold
  have ind' : c.before.2.indData c' np 0 1 rf := by
    rcases (published_indData p B roles c' np 0 1 rf).mp ind with h | ⟨m,hm,rfl,_⟩
    · exact h
    · exact absurd (former_newIdx hm) hnn
  have link' : c.before.2.ctorOf k c' 0 := by
    rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p B roles k c' 0).mp link with
      h | ⟨m,hm,d,hd,rfl,_⟩
    · exact h
    · exact absurd (former_newIdx hm) hnn
  have hk : HasType c.before k := (owners.ctorOf k c' 0 link').1
  have data' : c.before.2.ctorData k np nf q := by
    rcases (FamilySoundness.NestedPublicLookups.published_ctorData p B roles k np nf q).mp data with
      h | ⟨m,hm,d,hd,hidx,_⟩
    · exact h
    · exact absurd (hidx ▸ ctor_newIdx hm hd) (old_not_new cert hk)
  exact ⟨ind',link',data'⟩


/-- The projection, projection-body and structure-eta agreements of the published context. -/
theorem projection_agreements {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    {shape : ConLeche.BlockShape}
    (cert : Certificate roles ann c p shadow layout aux after)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (keep : Keeps E₀ E) (stored : StoredNested n E p) (inst : Installed n E₀ E p shape) :
    let A := p.published (markPrivate c.before c.hidden) roles
    ProjectionAgreement A.2.toDeclarations n E ∧ ProjectionBodiesAgree A.2.toDeclarations n E ∧
      StructureAgreement A.2.toDeclarations n E := by
  intro A
  let B := markPrivate c.before c.hidden
  obtain ⟨entryNd,disj,-⟩ := id_facts cert
  have formerUniv {m : Member} (hm : m ∈ p.original.members) :
      A.2.universeCount m.former.index = p.original.numUniverses := by
    obtain ⟨e,he,hi,hu⟩ := former_entry hm
    have := published_universeCount_entry p B roles entryNd disj he
    rw [hi] at this
    exact this.trans hu
  refine ⟨⟨?_⟩,?_,⟨?_⟩⟩
  · intro c' k np nf q rf ind link data
    by_cases hold : HasType c.before c'
    · obtain ⟨ind',link',data'⟩ := old_proj_facts cert owners hold ind link data
      obtain ⟨tbl,hit,rest⟩ := old.projection.tableLookup c' k np nf q rf ind' link' data'
      refine ⟨tbl,?_,rest.1,rest.2.1,rest.2.2.1,?_⟩
      · rw [inst.table_kept (old_not_new cert hold) (kept_of_hasType old.environment keep hold)]
        exact hit
      · rw [(published_old_columns p B roles (old_not_new cert hold)).2.2.2.2.2.2.2.2.2.1]
        exact rest.2.2.2
    · obtain ⟨m,hm,d,one,rfl,rfl,rfl,rfl,rflag,zero⟩ :=
        new_proj_providers cert owners inst.formerNodup ind link data hold
      obtain ⟨t,hit,sn,ct,np',nf',lps,bodies⟩ := inst.table stored hm zero one
      refine ⟨t,hit,ct,np',nf',?_⟩
      change t.levelParams.length = A.2.universeCount m.former.index
      rw [formerUniv hm,lps,VLean.FamilySoundness.NestedCheckedInstall.familyFormals_length]
  · intro c' k np nf q rf link ind data tbl cv p' f T hit ct i hi us ps x len size cx cp a b res
    by_cases hold : HasType c.before c'
    · obtain ⟨ind',link',data'⟩ := old_proj_facts cert owners hold ind link data
      have hk : HasType c.before k := (owners.ctorOf k c' 0 link').1
      rw [inst.table_kept (old_not_new cert hold) (kept_of_hasType old.environment keep hold)] at hit
      rw [kept_of_hasType old.environment keep hk] at ct
      exact old.projectionBodies c' k np nf q rf link' ind' data' tbl cv p' f T hit ct i hi us ps x len size
        cx cp a b res
    · obtain ⟨m,hm,d,one,rfl,rfl,rfl,rfl,rflag,zero⟩ :=
        new_proj_providers cert owners inst.formerNodup ind link data hold
      obtain ⟨t,tableHit,sn,ctn,np',nf',lps,bodies⟩ := inst.table stored hm zero one
      obtain rfl := Option.some.inj (hit.symm.trans tableHit)
      have stored_ctor := inst.ctor_hit hm (show d ∈ m.ctors by simp [one])
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj (ct.symm.trans stored_ctor))
      have raw := spine_of_cert (n := n) cert hm (show d ∈ m.ctors by simp [one])
      have bound := (inst.wf.consts _ (ConLeche.Env.find?_mem stored_ctor)).2.2.2.1
      apply VLean.Core.Families.storedField bodies _ bound (nf' ▸ hi) us ps x (size.trans np'.symm) cx cp
      · rw [lps,sn]; exact res
      · rw [np',nf']; exact raw
  · intro c' np ind cv caps hit
    by_cases hold : HasType c.before c'
    · have hnn := old_not_new cert hold
      have ind' : c.before.2.indData c' np 0 1 0 := by
        rcases (published_indData p B roles c' np 0 1 0).mp ind with h | ⟨m,hm,rfl,_⟩
        · exact h
        · exact absurd (former_newIdx hm) hnn
      rw [kept_of_hasType old.environment keep hold] at hit
      exact old.structureEta.etaFlag c' np ind' cv caps hit
    · rcases (published_indData p B roles c' np 0 1 0).mp ind with h | ⟨m,hm,rfl,rfl,zero,one,rflag⟩
      · exact absurd (owners.indData _ _ _ _ _ h) hold
      · obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
        obtain ⟨ms,hms,hdecl,found⟩ := inst.former_hit hi
        obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj (hit.symm.trans found))
        have notRec : p.original.recursive = false := by
          cases h : p.original.recursive
          · rfl
          · rw [h] at rflag; exact absurd rflag (by decide)
        have nIdx := inst.nIdx_at hms hi
        obtain ⟨ms',hms',_,_,hctors⟩ := inst.al.members i m hi
        obtain rfl := Option.some.inj (hms.symm.trans hms')
        rw [blockCapsAt_eta hms,nIdx,inst.recursive,notRec,hctors,← zero]
        simp [← one]


/-- **The published agreements of an accepted nested installation.** The old agreements, the
installation's shape and the three named residuals produce the agreements of the published
context at the pushed environment. The residuals are exactly:
`keys` (the rule keys of one recursor are distinct), `fire` (`FireLevels`: the level count of a
non-plain rule) and `domain` (the major-domain agreement). -/
theorem nested_agreements {roles ann c p shadow layout aux after} {n : Names} {E₀ E : ConLeche.Env}
    {shape : ConLeche.BlockShape}
    (cert : Certificate roles ann c p shadow layout aux after)
    (rolesNone : ∀ e ∈ p.original.entries, roles p.original e.position = none)
    (old : Agreements c.before.1 c.before.2 n E₀) (owners : OwnersTyped c.before)
    (arity : CtorArity c.before) (keep : Keeps E₀ E) (stored : StoredNested n E p)
    (inst : Installed n E₀ E p shape)
    (keys : ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup) (fire : FireLevels n E p)
    (domain : RecursorDomainAgreement (p.published (markPrivate c.before c.hidden) roles).1
      (p.published (markPrivate c.before c.hidden) roles).2 n E) :
    Agreements after.1 after.2 n E := by
  rw [cert.publication]
  obtain ⟨proj,bodies,eta⟩ := projection_agreements cert old owners keep stored inst
  obtain ⟨recData,ctorL,familyL⟩ := recursor_lookups cert old owners keep stored
    (fun m hm d hd m' hm' d' hd' e => (ctor_unique cert m hm d hd m' hm' d' hd' e).1)
  obtain ⟨lift,ind⟩ := quotient_agreements cert rolesNone old
  exact ⟨environment_agreement cert rolesNone old owners keep stored,proj,bodies,eta,
    ⟨recData,ctorL,familyL,item_agreement cert old owners keep stored arity inst.inj keys fire⟩,
    domain,recursorK_agreement cert old owners keep,lift,ind⟩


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
    have := block_ctor_nodup p.original (id_facts cert).1 hm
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

end VLean.TermAdmission.NestedAgreements
