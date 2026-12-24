import Proof.K.Nested.Formation.Sources.Declared

/-! The valid source entries at one index. Apart from the type-only entries,
which are valid at every typed index, they all have the same record, and an
entry of a family is the only one at its index. An alias and the definition
with the same value are different entries with the same record. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Sources
open Core Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck TermAdmission
open FamilySoundness.NestedSourceEnv (Origin former_entry ctor_entry)
open FamilySoundness.NestedSourcesBridge (ctorOK_of_admits)

variable {ds : List Declaration} {before : Context}

/-- A former or a constructor. -/
def InFamily : SourceEntry → Prop
  | .former _ _ | .ctor _ _ _ _ _ => True
  | _ => False

/-- An entry which records more than its type. -/
def Informative : SourceEntry → Prop
  | .typeOnly _ _ _ => False
  | _ => True

theorem InFamily.informative {e : SourceEntry} (h : InFamily e) : Informative e := by
  cases e <;> first | exact h | trivial

theorem group_origin {g : SourceGroup} (mem : g ∈ sourceGroups ds) :
    ∃ b, Origin ds b ∧ g = SourceGroup.ofBlock b := by
  obtain ⟨d, among, eq⟩ := List.mem_filterMap.mp mem
  cases d with
  | point | quotient => cases eq
  | family b => cases eq; exact ⟨b, .inl among, rfl⟩
  | nested p => cases eq; exact ⟨p.original, .inr ⟨p, among, rfl⟩, rfl⟩

private def sourceMember (x : Families.Member) : SourceMember :=
  ⟨x.former, x.numIndices, x.ctors.map (·.toConstant)⟩

private theorem member_origin {b : Block} {m : SourceMember} (mem : m ∈ (SourceGroup.ofBlock b).members) :
    
    ∃ (i : Nat) (x : Families.Member), b.members[i]? = some x ∧ m = sourceMember x := by
  obtain ⟨x, among, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at_⟩ := List.getElem?_of_mem among
  exact ⟨i, x, at_, rfl⟩

private theorem ctor_origin {x : Families.Member} {j : Nat} {c : Constant}
    (at_ : (sourceMember x).ctors[j]? = some c) : ∃ k, x.ctors[j]? = some k ∧ c = k.toConstant := by
  simp only [sourceMember, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨k, hit, rfl⟩ := at_
  exact ⟨k, hit, rfl⟩

/-- The declaration entry of a valid family entry determines it. -/
private def At (ds : List Declaration) (e : SourceEntry) (b : Block) (x : Entry) : Prop :=
  Origin ds b ∧ x ∈ b.entries ∧ x.constant.index = e.index ∧
    ((∃ (i : Nat) (m : Families.Member), b.members[i]? = some m ∧ x.position = .former i ∧
        e = .former (SourceGroup.ofBlock b) (sourceMember m)) ∨
      ∃ (i j : Nat) (m : Families.Member) (k : Constructor), b.members[i]? = some m ∧
        m.ctors[j]? = some k ∧ x.position = .ctor i j ∧
        e = .ctor (SourceGroup.ofBlock b) (sourceMember m) k.toConstant j k.numFields)

private theorem at_of_valid (h : Admits ds before) {e : SourceEntry}
    (valid : e.valid before (sourceGroups ds)) (kind : InFamily e) : ∃ b x, At ds e b x := by
  cases e with
  | typeOnly | alias | definition => exact kind.elim
  | former g m =>
    obtain ⟨_, _, group, member, _⟩ := valid
    obtain ⟨b, o, rfl⟩ := group_origin group
    obtain ⟨i, y, at_, rfl⟩ := member_origin member
    exact ⟨b, _, o, former_entry at_, rfl, .inl ⟨i, y, at_, rfl, rfl⟩⟩
  | ctor g m c j nf =>
    obtain ⟨_, _, group, member, position, _, q, data⟩ := valid
    obtain ⟨b, o, rfl⟩ := group_origin group
    obtain ⟨i, y, at_, rfl⟩ := member_origin member
    obtain ⟨k, hit, rfl⟩ := ctor_origin position
    have published := (ctor_published h o (List.mem_of_getElem? at_) hit).2
    obtain ⟨-, rfl⟩ := (ctorOK_of_admits h).1 _ _ _ _ _ _ _ data published
    exact ⟨b, _, o, ctor_entry at_ hit, rfl, .inr ⟨i, j, y, k, at_, hit, rfl, rfl⟩⟩

/-- A valid former or constructor is the only family entry at its index. -/
theorem family_unique (h : Admits ds before) {e e' : SourceEntry}
    (valid : e.valid before (sourceGroups ds)) (valid' : e'.valid before (sourceGroups ds))
    (kind : InFamily e) (kind' : InFamily e') (same : e.index = e'.index) : e = e' := by
  obtain ⟨b, x, o, mem, index, shape⟩ := at_of_valid h valid kind
  obtain ⟨b', x', o', mem', index', shape'⟩ := at_of_valid h valid' kind'
  obtain ⟨rfl, rfl⟩ := entry_unique h o o' mem mem' (index.trans (same.trans index'.symm))
  rcases shape with ⟨i, m, at_, pos, rfl⟩ | ⟨i, j, m, k, at_, hit, pos, rfl⟩ <;>
    rcases shape' with ⟨i', m', at', pos', rfl⟩ | ⟨i', j', m', k', at', hit', pos', rfl⟩
  · obtain rfl := Position.former.inj (pos.symm.trans pos')
    obtain rfl := Option.some.inj (at_.symm.trans at')
    rfl
  · cases pos.symm.trans pos'
  · cases pos.symm.trans pos'
  · obtain ⟨rfl, rfl⟩ := Position.ctor.inj (pos.symm.trans pos')
    obtain rfl := Option.some.inj (at_.symm.trans at')
    obtain rfl := Option.some.inj (hit.symm.trans hit')
    rfl

theorem valid_typed {groups : List SourceGroup} {e : SourceEntry} (valid : e.valid before groups) :
    ∃ q, before.1.constType e.index e.arity e.type q := valid.1

/-- An entry with a value is recorded through this value. -/
private theorem value_of_valid {groups : List SourceGroup} {e : SourceEntry}
    (valid : e.valid before groups) (kind : Informative e) (other : ¬InFamily e) :
    ∃ v q, before.1.constValue e.index v q ∧
      e.record = .defnInfo e.value (encode (formals e.arity) v) .abbrev := by
  cases e with
  | typeOnly => exact kind.elim
  | former | ctor => exact (other trivial).elim
  | alias i target sort =>
    obtain ⟨_, _, _, _, _, q, _, value⟩ := valid
    exact ⟨_, q, value, rfl⟩
  | definition i arity type body =>
    obtain ⟨_, _, _, _, _, _, q, _, value⟩ := valid
    exact ⟨_, q, value, rfl⟩

private theorem family_valueless (h : Admits ds before) {e : SourceEntry}
    (valid : e.valid before (sourceGroups ds)) (kind : InFamily e) {v : Expr} {q : Nat} :
    ¬before.1.constValue e.index v q := by
  obtain ⟨b, x, o, mem, index, _⟩ := at_of_valid h valid kind
  exact index ▸ entry_valueless h o mem

/-- Valid entries at one index have the same declared constant. -/
theorem value_eq (h : Admits ds before) {groups : List SourceGroup} {e e' : SourceEntry}
    (valid : e.valid before groups) (valid' : e'.valid before groups) (same : e.index = e'.index) :
    e.value = e'.value := by
  obtain ⟨q, typed⟩ := valid_typed valid
  obtain ⟨q', typed'⟩ := valid_typed valid'
  obtain ⟨arity, type⟩ := type_unique h typed (same.symm ▸ typed')
  simp only [SourceEntry.value, same, arity, type]

/-- At a family entry, the other valid entries are type-only. -/
theorem family_only (h : Admits ds before) {e e' : SourceEntry}
    (valid : e.valid before (sourceGroups ds)) (valid' : e'.valid before (sourceGroups ds))
    (kind : InFamily e) (kind' : Informative e') (same : e.index = e'.index) : e = e' := by
  by_cases other : InFamily e'
  · exact family_unique h valid valid' kind other same
  · obtain ⟨v, q, value, _⟩ := value_of_valid valid' kind' other
    exact (family_valueless h valid kind (same ▸ value)).elim

/-- Valid entries at one index have the same record, except for type-only entries. -/
theorem record_unique (h : Admits ds before) {e e' : SourceEntry}
    (valid : e.valid before (sourceGroups ds)) (valid' : e'.valid before (sourceGroups ds))
    (kind : Informative e) (kind' : Informative e') (same : e.index = e'.index) :
    e.record = e'.record := by
  by_cases family : InFamily e
  · rw [family_only h valid valid' family kind' same]
  by_cases family' : InFamily e'
  · rw [family_only h valid' valid family' kind same.symm]
  obtain ⟨v, q, value, record⟩ := value_of_valid valid kind family
  obtain ⟨v', q', value', record'⟩ := value_of_valid valid' kind' family'
  obtain rfl := value_unique h value (same ▸ value')
  obtain ⟨_, typed⟩ := valid_typed valid
  obtain ⟨_, typed'⟩ := valid_typed valid'
  rw [record, record', value_eq h valid valid' same, (type_unique h typed (same ▸ typed')).1]

private theorem entry_typed (h : Admits ds before) {b : Block} (o : Origin ds b) {e : Entry}
    (he : e ∈ b.entries) : before.1.constType e.constant.index e.universes e.constant.type 0 := by
  refine (typed_iff h _ _ _ _).mpr ?_
  have inside := List.mem_map_of_mem
    (f := fun e : Entry => (e.constant.index, e.universes, e.constant.type)) he
  rcases o with fam | ⟨p, nested, rfl⟩
  · exact List.mem_flatMap.mpr ⟨_, fam, inside⟩
  · exact List.mem_flatMap.mpr ⟨_, nested, List.mem_append_left _ inside⟩

/-- Every member of an earlier group is a valid former entry. -/
theorem former_valid (h : Admits ds before) {g : SourceGroup} {m : SourceMember}
    (group : g ∈ sourceGroups ds) (member : m ∈ g.members) :
    (SourceEntry.former g m).valid before (sourceGroups ds) := by
  have groupMem := group
  have memberMem := member
  obtain ⟨b, o, rfl⟩ := group_origin group
  obtain ⟨i, y, at_, rfl⟩ := member_origin member
  have typed := entry_typed h o (former_entry at_)
  refine ⟨⟨0, typed⟩, type_syntax h typed, groupMem, memberMem, ?_⟩
  simpa only [sourceMember, SourceGroup.ofBlock, List.length_map]
    using former_published h o (List.mem_of_getElem? at_)

/-- Every constructor of an earlier group is a valid entry at its published
field count. -/
theorem ctor_valid (h : Admits ds before) {g : SourceGroup} {m : SourceMember}
    (group : g ∈ sourceGroups ds) (member : m ∈ g.members) {j : Nat} {c : Constant}
    (position : m.ctors[j]? = some c) :
    ∃ nf, (SourceEntry.ctor g m c j nf).valid before (sourceGroups ds) := by
  have groupMem := group
  have memberMem := member
  obtain ⟨b, o, rfl⟩ := group_origin group
  obtain ⟨i, y, at_, rfl⟩ := member_origin member
  obtain ⟨k, hit, rfl⟩ := ctor_origin position
  obtain ⟨link, data⟩ := ctor_published h o (List.mem_of_getElem? at_) hit
  have typed := entry_typed h o (ctor_entry at_ hit)
  exact ⟨k.numFields, ⟨0, typed⟩, type_syntax h typed, groupMem, memberMem, position, link, 0, data⟩

end VLean.K.Nested.Formation.Sources
