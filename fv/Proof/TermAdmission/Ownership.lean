import Spec.TermAdmission.Admitted
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families

/-- The family rule determines which facts are published, independently of
the particular certificate used to admit the block. -/
theorem familyResult {roles : Roles} {annotations : Nat → Option Nat} {before after : Context} {b : Block}
    (step : FamilyStep roles annotations before b after) : after = published roles before b := by
  cases step <;> rfl

theorem familyNamesDistinct {roles : Roles} {annotations : Nat → Option Nat} {before after : Context} {b : Block}
    (step : FamilyStep roles annotations before b after) :
    (b.entries.map (·.constant.name)).Nodup := by
  cases step <;> assumption

private theorem typeOfEntry {b : Block} {roles : Roles} {Γ : Context} {e : Entry} (h : e ∈ b.entries) :
    HasType (published roles Γ b) e.constant.index :=
  ⟨_,_,0,.inr ⟨e,h,rfl,rfl,rfl⟩⟩

private theorem familyOwners {Γ : Context} (old : OwnersTyped Γ) (roles : Roles) (b : Block) :
    OwnersTyped (published roles Γ b) := by
  let next := published roles Γ b
  have carry {i} (h : HasType Γ i) : HasType next i := by
    obtain ⟨u,t,q,ht⟩ := h; exact ⟨u,t,q,.inl ht⟩
  have entries {m : Member} (hm : m ∈ b.members) :
      HasType next m.former.index ∧ HasType next m.recursor.index ∧
        ∀ c ∈ m.ctors, HasType next c.index := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have hm' := List.mk_mem_zipIdx_iff_getElem?.mpr hi
    constructor
    · apply typeOfEntry (e := ⟨m.former,.former i,_⟩)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m,i),hm',rfl⟩))
    constructor
    · apply typeOfEntry (e := ⟨m.recursor,.recursor i,_⟩)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),hm',rfl⟩)
    · intro c hc
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
      apply typeOfEntry (e := ⟨c.toConstant,.ctor i j,_⟩)
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(m,i),hm',List.mem_map.mpr ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩))
  refine ⟨fun _ _ _ _ h => ⟨_,_,_,h⟩,fun _ _ _ h => carry (old.constValue _ _ _ h),?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ _ (h | ⟨m,hm,rfl,_,_⟩)
    · exact carry (old.recData _ _ _ _ h)
    · exact (entries hm).2.1
  · rintro _ _ _ (h | ⟨m,hm,c,hc,rfl,rfl⟩)
    · exact (old.ctorOf _ _ _ h).imp carry carry
    · exact ⟨(entries hm).2.2 c (List.mem_iff_getElem?.mpr ⟨_,hc⟩),(entries hm).1⟩
  · rintro _ _ _ _ _ (h | ⟨m,hm,rfl,_,_,_,_⟩)
    · exact carry (old.indData _ _ _ _ _ h)
    · exact (entries hm).1
  · rintro _ _ _ _ (h | ⟨m,hm,c,hc,rfl,_,_⟩)
    · exact carry (old.ctorData _ _ _ _ h)
    · exact (entries hm).2.2 c hc
  · rintro _ _ _ (h | ⟨m,hm,rfl,_,_⟩)
    · exact carry (old.recK _ _ _ h)
    · exact (entries hm).2.1
  · rintro _ _ _ _ _ (h | ⟨m,hm,c,hc,rfl,rfl,_,_⟩)
    · exact (old.recItem _ _ _ _ _ h).imp carry carry
    · exact ⟨(entries hm).2.1,(entries hm).2.2 c (List.mem_iff_getElem?.mpr ⟨_,hc⟩)⟩

/-- Absence of a published type excludes old operand-independent literal pins
at an index. A family assigns those pins only to the entries it types. -/
def FreshPins (Γ : Context) : Prop := ∀ i, Fresh Γ i →
  Γ.1.natAddress i = false ∧ Γ.1.natCtorAddress i = none ∧ Γ.1.boolCtorAddress i = none

private theorem familyPins {Γ : Context} (prev : FreshPins Γ) {b : Block} {roles : Roles} :
    FreshPins (published roles Γ b) := by
  intro i vacant
  have old := prev i (fun _ _ _ h => vacant _ _ _ (.inl h))
  have miss : b.entries.find? (fun e => e.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro e mem hit
    exact vacant _ _ 0 (.inr ⟨e,mem,beq_iff_eq.mp hit,rfl,rfl⟩)
  simpa only [published,withTypes,miss,Option.map_none,Option.getD_none] using old

private theorem pointPins {Γ : Context} (prev : FreshPins Γ) {i ar t v k prim eager elim sp qp} :
    FreshPins (publish Γ i ar t v k prim eager elim sp qp) :=
  fun c h => prev c (fun _ _ _ old => h _ _ _ (.inl old))

theorem owned {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) : OwnersTyped Γ ∧ FreshPins Γ := by
  induction h with
  | empty =>
    refine ⟨?_,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
    constructor <;> intros <;> contradiction
  | point _ _ step ih =>
    cases step; exact ⟨publishOwners ih.1 _ _ _ _ _ _ _ _ _ _,pointPins ih.2⟩
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> exact ⟨publishOwners ih.1 _ _ _ _ _ _ _ _ _ _,pointPins ih.2⟩
  | family _ _ _ _ step ih =>
    rw [familyResult step]
    exact ⟨familyOwners ih.1 _ _,familyPins ih.2⟩

end VLean.TermAdmission
