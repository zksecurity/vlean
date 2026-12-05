import Proof.Families.PublicationOrigins
import Proof.Families.MutualEntries

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem byOwnerOfUnion {earlier observed old added : Prop}
    (extract : observed → old ∨ added) (left : old → earlier) (right : added → ¬earlier) :
    ByOwner earlier observed old added :=
  ⟨fun h obs => (extract obs).resolve_right (fun added => right added h),
    fun h obs => (extract obs).resolve_left (fun old => h (left old))⟩

/-- The block of any number of members is fresh before publication, and
every earlier fact belongs to an earlier typed constant. -/
structure MutualSource (Γ : Context) (b : Block) : Prop where
  unused : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index
  owners : OwnersTyped Γ

private theorem nodupMapInj' {α β : Type _} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, h, x, y, hx, hy, eq => by
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact ex.trans ey.symm
    · subst ex; exact absurd ⟨y,hy',eq.symm⟩ h.1
    · subst ey; exact absurd ⟨x,hx',eq⟩ h.1
    · exact nodupMapInj' h.2 hx' hy' eq

/-- Distinct entry indices identify a former by its index. -/
theorem Block.formerUnique (b : Block) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    {a a' : Member} (ha : a ∈ b.members) (ha' : a' ∈ b.members) (eq : a.former.index = a'.former.index) :
    a = a' := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨i',hi',rfl⟩ := List.getElem_of_mem ha'
  have e := b.formerEntryAt ⟨i,hi⟩
  have e' := b.formerEntryAt ⟨i',hi'⟩
  simp only [Fin.getElem_fin] at e e'
  have same := nodupMapInj' indexNames e e' eq
  have pos := congrArg Entry.position same
  simp only [Position.former.injEq] at pos
  subst pos; rfl

/-- Distinct entry indices identify a constructor and its member by its index. -/
theorem Block.ctorUnique (b : Block) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    {a a' : Member} {d d' : Constructor} (ha : a ∈ b.members) (hd : d ∈ a.ctors)
    (ha' : a' ∈ b.members) (hd' : d' ∈ a'.ctors) (eq : d.index = d'.index) : a = a' ∧ d = d' := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨i',hi',rfl⟩ := List.getElem_of_mem ha'
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hd
  obtain ⟨j',hj',rfl⟩ := List.getElem_of_mem hd'
  have e := b.constructorEntryAt ⟨i,hi⟩ ⟨j,hj⟩
  have e' := b.constructorEntryAt ⟨i',hi'⟩ ⟨j',hj'⟩
  simp only [Fin.getElem_fin] at e e'
  have same := nodupMapInj' indexNames e e' eq
  have pos := congrArg Entry.position same
  simp only [Position.ctor.injEq] at pos
  obtain ⟨rfl,rfl⟩ := pos
  exact ⟨rfl,rfl⟩

/-- Distinct entry indices identify a recursor by its index. -/
theorem Block.recursorUnique (b : Block) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    {a a' : Member} (ha : a ∈ b.members) (ha' : a' ∈ b.members) (eq : a.recursor.index = a'.recursor.index) :
    a = a' := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨i',hi',rfl⟩ := List.getElem_of_mem ha'
  have e := b.recursorEntryAt ⟨i,hi⟩
  have e' := b.recursorEntryAt ⟨i',hi'⟩
  simp only [Fin.getElem_fin] at e e'
  have same := nodupMapInj' indexNames e e' eq
  have pos := congrArg Entry.position same
  simp only [Position.recursor.injEq] at pos
  subst pos; rfl

/-- The published universe count of a member former is the block's. -/
theorem Block.formerUniverses (b : Block) (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (roles : Roles) (Γ : Context) {a : Member} (ha : a ∈ b.members) :
    (published roles Γ b).2.universeCount a.former.index = b.numUniverses := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  have e := b.formerEntryAt ⟨i,hi⟩
  simp only [Fin.getElem_fin] at e
  cases h : b.entries.find? (fun e => e.constant.index == b.members[i].former.index) with
  | none =>
    exact absurd (List.find?_eq_none.mp h _ e) (by simp)
  | some x =>
    have mem := List.mem_of_find?_eq_some h
    have key : x.constant.index = b.members[i].former.index := by
      simpa using List.find?_some h
    have same := nodupMapInj' indexNames mem e key
    simp [published,withTypes,h,same]

namespace MutualSource
variable {Γ b} (s : MutualSource Γ b) {roles : Roles}
include s

theorem freshFormer {m : Member} (mem : m ∈ b.members) : ¬HasType Γ m.former.index := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  rintro ⟨u,t,q,h⟩
  exact s.unused _ (by simpa only [Fin.getElem_fin] using b.formerEntryAt ⟨i,hi⟩) u t q h

theorem freshRec {m : Member} (mem : m ∈ b.members) : ¬HasType Γ m.recursor.index := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  rintro ⟨u,t,q,h⟩
  exact s.unused _ (by simpa only [Fin.getElem_fin] using b.recursorEntryAt ⟨i,hi⟩) u t q h

theorem freshCtor {m : Member} (mem : m ∈ b.members) {c : Constructor} (hc : c ∈ m.ctors) :
    ¬HasType Γ c.index := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
  rintro ⟨u,t,q,h⟩
  exact s.unused _ (by simpa only [Fin.getElem_fin] using b.constructorEntryAt ⟨i,hi⟩ ⟨j,hj⟩) u t q h

theorem ind {c p i nc f} :
    ByOwner (HasType Γ c) ((published roles Γ b).2.indData c p i nc f) (Γ.2.indData c p i nc f)
      (∃ m ∈ b.members, c = m.former.index ∧ p = b.numParams ∧ i = m.numIndices ∧
        nc = m.ctors.length ∧ f = b.recursive.toNat) := by
  refine byOwnerOfUnion ?_ (s.owners.indData c p i nc f) ?_
  · rintro (old | ⟨a,ha,rfl,params,indices,count,flag⟩)
    · exact Or.inl old
    · exact Or.inr ⟨a,ha,rfl,params,indices,count,flag⟩
  · rintro ⟨a,ha,rfl,_,_,_,_⟩; exact s.freshFormer ha

theorem recData {k p i q} :
    ByOwner (HasType Γ k) ((published roles Γ b).1.recData k p i q) (Γ.1.recData k p i q)
      (∃ m ∈ b.members, k = m.recursor.index ∧ p = b.recPrefix ∧ i = m.numIndices) := by
  refine byOwnerOfUnion ?_ (s.owners.recData k p i q) ?_
  · rintro (old | ⟨a,ha,rfl,params,indices⟩)
    · exact Or.inl old
    · exact Or.inr ⟨a,ha,rfl,params,indices⟩
  · rintro ⟨a,ha,rfl,_,_⟩; exact s.freshRec ha

theorem ctor {k p f q} :
    ByOwner (HasType Γ k) ((published roles Γ b).2.ctorData k p f q) (Γ.2.ctorData k p f q)
      (∃ m ∈ b.members, ∃ d ∈ m.ctors, k = d.index ∧ p = b.numParams ∧ f = d.numFields) := by
  refine byOwnerOfUnion ?_ (s.owners.ctorData k p f q) ?_
  · rintro (old | ⟨a,ha,d,hd,rfl,np,nf⟩)
    · exact Or.inl old
    · exact Or.inr ⟨a,ha,d,hd,rfl,np,nf⟩
  · rintro ⟨a,ha,d,hd,rfl,_,_⟩; exact s.freshCtor ha hd

theorem kFlag {k p q} :
    ByOwner (HasType Γ k) ((published roles Γ b).2.recK k p q) (Γ.2.recK k p q)
      (∃ m ∈ b.members, k = m.recursor.index ∧ m.isK = true ∧ p = b.numParams) := by
  refine byOwnerOfUnion ?_ (s.owners.recK k p q) ?_
  · rintro (old | ⟨a,ha,rfl,hk,np⟩)
    · exact Or.inl old
    · exact Or.inr ⟨a,ha,rfl,hk,np⟩
  · rintro ⟨a,ha,rfl,_,_⟩; exact s.freshRec ha

/-- A constructor link may be joined on either its constructor or its former. -/
theorem link {k c j} :
    let obs := (published roles Γ b).2.ctorOf k c j
    let old := Γ.2.ctorOf k c j
    let added := ∃ m ∈ b.members, ∃ d, m.ctors[j]? = some d ∧ c = m.former.index ∧ k = d.index
    ByOwner (HasType Γ k) obs old added ∧ ByOwner (HasType Γ c) obs old added := by
  intro obs old added
  have split : obs → old ∨ added := by
    rintro (prev | ⟨a,ha,d,atD,rfl,rfl⟩)
    · exact Or.inl prev
    · exact Or.inr ⟨a,ha,_,atD,rfl,rfl⟩
  refine ⟨byOwnerOfUnion split (fun x => (s.owners.ctorOf _ _ _ x).1) ?_,
    byOwnerOfUnion split (fun x => (s.owners.ctorOf _ _ _ x).2) ?_⟩
  · rintro ⟨a,ha,d,atD,_,rfl⟩; exact s.freshCtor ha (List.mem_of_getElem? atD)
  · rintro ⟨a,ha,_,_,rfl,_⟩; exact s.freshFormer ha

theorem item {r j f k rhs} :
    ByOwner (HasType Γ r) ((published roles Γ b).2.recItem r j f k rhs) (Γ.2.recItem r j f k rhs)
      (∃ m ∈ b.members, ∃ d, m.ctors[j]? = some d ∧ r = m.recursor.index ∧ k = d.index ∧
        f = d.numFields ∧ rhs = d.rhs) := by
  refine byOwnerOfUnion ?_ (fun x => (s.owners.recItem _ _ _ _ _ x).1) ?_
  · rintro (old | ⟨a,ha,d,atD,rfl,rfl,nf,hr⟩)
    · exact Or.inl old
    · exact Or.inr ⟨a,ha,_,atD,rfl,rfl,nf,hr⟩
  · rintro ⟨a,ha,_,_,rfl,_,_,_⟩; exact s.freshRec ha

end MutualSource
end VLean.Core.Families
