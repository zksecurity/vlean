import Proof.Families.SingleEntries
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

/-- Looking up a fact by a previously typed index selects its earlier
provider. A fresh index selects a member of this block. -/
structure ByOwner (earlier observed old added : Prop) : Prop where
  previous : earlier → observed → old
  current : ¬earlier → observed → added

private theorem ByOwner.ofUnion {earlier observed old added : Prop}
    (extract : observed → old ∨ added) (left : old → earlier) (right : added → ¬earlier) :
    ByOwner earlier observed old added :=
  ⟨fun h obs => (extract obs).resolve_right (fun added => right added h),
    fun h obs => (extract obs).resolve_left (fun old => h (left old))⟩

structure SingleSource (Γ : Context) (b : Block) (member : Member) : Prop where
  one : b.members = [member]
  unused : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index
  owners : OwnersTyped Γ

namespace SingleSource
variable {Γ b m} (s : SingleSource Γ b m) {roles : Roles}
include s

theorem freshFormer : ¬HasType Γ m.former.index := by
  rintro ⟨u,t,q,h⟩; exact s.unused _ (formerEntry s.one) u t q h

theorem freshRec : ¬HasType Γ m.recursor.index := by
  rintro ⟨u,t,q,h⟩; exact s.unused _ (recEntry s.one) u t q h

theorem freshCtor {c : Constructor} (mem : c ∈ m.ctors) : ¬HasType Γ c.index := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  rintro ⟨u,t,q,h⟩
  exact s.unused _ (List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt s.one hj))) u t q h

theorem ind {c p i nc f} :
    ByOwner (HasType Γ c) ((published roles Γ b).2.indData c p i nc f) (Γ.2.indData c p i nc f)
      (c = m.former.index ∧ p = b.numParams ∧ i = m.numIndices ∧ nc = m.ctors.length ∧ f = b.recursive.toNat) := by
  refine ByOwner.ofUnion ?_ (s.owners.indData c p i nc f) ?_
  · rintro (old | ⟨a,ha,rfl,params,indices,count,flag⟩)
    · exact Or.inl old
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨rfl,params,indices,count,flag⟩
  · rintro ⟨rfl,_,_,_,_⟩; exact s.freshFormer

theorem recData {k p i q} :
    ByOwner (HasType Γ k) ((published roles Γ b).1.recData k p i q) (Γ.1.recData k p i q)
      (k = m.recursor.index ∧ p = b.recPrefix ∧ i = m.numIndices) := by
  refine ByOwner.ofUnion ?_ (s.owners.recData k p i q) ?_
  · rintro (old | ⟨a,ha,rfl,params,indices⟩)
    · exact Or.inl old
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨rfl,params,indices⟩
  · rintro ⟨rfl,_,_⟩; exact s.freshRec

theorem ctor {k p f q} :
    ByOwner (HasType Γ k) ((published roles Γ b).2.ctorData k p f q) (Γ.2.ctorData k p f q)
      (∃ d ∈ m.ctors, k = d.index ∧ p = b.numParams ∧ f = d.numFields) := by
  refine ByOwner.ofUnion ?_ (s.owners.ctorData k p f q) ?_
  · rintro (old | ⟨a,ha,d,hd,rfl,np,nf⟩)
    · exact Or.inl old
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨d,hd,rfl,np,nf⟩
  · rintro ⟨d,hd,rfl,_,_⟩; exact s.freshCtor hd

theorem kFlag {k p q} :
    ByOwner (HasType Γ k) ((published roles Γ b).2.recK k p q) (Γ.2.recK k p q)
      (k = m.recursor.index ∧ m.isK = true ∧ p = b.numParams) := by
  refine ByOwner.ofUnion ?_ (s.owners.recK k p q) ?_
  · rintro (old | ⟨a,ha,rfl,hk,np⟩)
    · exact Or.inl old
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨rfl,hk,np⟩
  · rintro ⟨rfl,_,_⟩; exact s.freshRec

/-- A constructor link may be joined on either its constructor or its former. -/
theorem link {k c j} :
    let obs := (published roles Γ b).2.ctorOf k c j
    let old := Γ.2.ctorOf k c j
    let added := ∃ d, m.ctors[j]? = some d ∧ c = m.former.index ∧ k = d.index
    ByOwner (HasType Γ k) obs old added ∧ ByOwner (HasType Γ c) obs old added := by
  intro obs old added
  have split : obs → old ∨ added := by
    rintro (prev | ⟨a,ha,d,atD,rfl,rfl⟩)
    · exact Or.inl prev
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨_,atD,rfl,rfl⟩
  refine ⟨.ofUnion split (fun x => (s.owners.ctorOf _ _ _ x).1) ?_,
    .ofUnion split (fun x => (s.owners.ctorOf _ _ _ x).2) ?_⟩
  · rintro ⟨d,atD,_,rfl⟩; exact s.freshCtor (List.mem_of_getElem? atD)
  · rintro ⟨_,_,rfl,_⟩; exact s.freshFormer

theorem item {r j f k rhs} :
    ByOwner (HasType Γ r) ((published roles Γ b).2.recItem r j f k rhs) (Γ.2.recItem r j f k rhs)
      (∃ d, m.ctors[j]? = some d ∧ r = m.recursor.index ∧ k = d.index ∧ f = d.numFields ∧ rhs = d.rhs) := by
  refine ByOwner.ofUnion ?_ (fun x => (s.owners.recItem _ _ _ _ _ x).1) ?_
  · rintro (old | ⟨a,ha,d,atD,rfl,rfl,nf,hr⟩)
    · exact Or.inl old
    · obtain rfl : a = m := List.mem_singleton.mp (s.one ▸ ha)
      exact Or.inr ⟨_,atD,rfl,rfl,nf,hr⟩
  · rintro ⟨_,_,rfl,_,_,_⟩; exact s.freshRec

end SingleSource
end VLean.Core.Families
