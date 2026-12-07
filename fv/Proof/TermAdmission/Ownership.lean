import Spec.TermAdmission.Admitted
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families
open Core.Families.Nested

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

theorem nestedType {p : PublicBlock} {Γ : Context} {roles : Roles} {i : Nat} :
    HasType (p.published Γ roles) i ↔ HasType Γ i ∨ ∃ e ∈ p.constants, e.index = i := by
  constructor
  · rintro ⟨u,t,q,(old | ⟨_,r,mem,eq,_,_⟩)⟩
    · rcases old with old | ⟨e,mem,eq,_,_⟩
      · exact .inl ⟨u,t,q,old⟩
      · exact .inr ⟨e.constant,List.mem_append_left _ (List.mem_map_of_mem mem),eq⟩
    · exact .inr ⟨r.constant,List.mem_append_right _ (List.mem_map_of_mem mem),eq⟩
  · rintro (⟨u,t,q,old⟩ | ⟨e,mem,rfl⟩)
    · exact ⟨u,t,q,.inl (.inl old)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
        exact ⟨e.universes,e.constant.type,0,.inl (.inr ⟨e,he,rfl,rfl,rfl⟩)⟩
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        exact ⟨_,r.constant.type,0,.inr ⟨rfl,r,hr,rfl,rfl,rfl⟩⟩

theorem nestedFresh {roles ann c p shadow layout aux after}
    (step : Certificate roles ann c p shadow layout aux after)
    {v : Constant} (hv : v ∈ p.constants) : Fresh c.before v.index := by
  have hit : v.index ∈ (p.original.entries.map (·.constant.index) ++
      p.auxiliary.map (·.constant.index)) ++ c.hidden := by
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  intro u t q
  exact (step.fresh.2 _ (by simpa only [List.append_assoc] using hit)).2 u t q

private theorem nestedOwners {roles ann c p shadow layout aux after}
    (step : Certificate roles ann c p shadow layout aux after)
    (old : OwnersTyped c.before) : OwnersTyped after := by
  rw [step.publication]
  let base := markPrivate c.before c.hidden
  let O := published roles base p.original
  let N := p.published base roles
  have baseOwners : OwnersTyped base :=
    ⟨old.constType,old.constValue,old.recData,old.ctorOf,old.indData,
      old.ctorData,old.recK,old.recItem⟩
  have ordinary : OwnersTyped O := familyOwners baseOwners roles p.original
  have carry {i} (h : HasType O i) : HasType N i := by
    obtain ⟨u,t,q,ht⟩ := h; exact ⟨u,t,q,.inl ht⟩
  have prior {i} (h : HasType c.before i) : HasType N i :=
    nestedType.mpr (.inl h)
  have recType {r : RecursorRecord} (hm : r ∈ p.recursors) : HasType N r.constant.index := by
    apply nestedType.mpr; right
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m,memMember,rfl⟩ := List.mem_map.mp hm
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp memMember
      let e : Entry := ⟨m.recursor,.recursor i,p.original.numUniverses + p.original.large.toNat⟩
      refine ⟨m.recursor,List.mem_append_left _ (List.mem_map.mpr ⟨e,?_,rfl⟩),rfl⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩)
    · exact ⟨r.constant,List.mem_append_right _ (List.mem_map_of_mem hm),rfl⟩
  refine ⟨fun _ _ _ _ h => ⟨_,_,_,h⟩,fun _ _ _ h => prior (old.constValue _ _ _ h),?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ _ (h | ⟨r,hm,rfl,_,_⟩)
    · exact prior (old.recData _ _ _ _ h)
    · exact recType hm
  · intro k i j h
    exact (ordinary.ctorOf k i j h).imp carry carry
  · intro i np ni nc r h
    exact carry (ordinary.indData i np ni nc r h)
  · intro k np nf q h
    exact carry (ordinary.ctorData k np nf q h)
  · intro r np q h
    exact carry (ordinary.recK r np q h)
  · rintro r j nf k rhs (h | ⟨rec,hm,item,hi,rfl,rfl,rfl,rfl⟩)
    · exact (old.recItem _ _ _ _ _ h).imp prior prior
    · refine ⟨recType hm,?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨m,memMember,rfl⟩ := List.mem_map.mp hm
        have row : (O.2.recItem m.recursor.index j item.numFields item.ctor item.rhs) := by
          rw [List.getElem?_map] at hi
          cases hc : m.ctors[j]? with
          | none => simp [hc] at hi
          | some ctor =>
            have eq := Option.some.inj (by simpa only [hc, Option.map_some] using hi :
              some (⟨ctor.index,ctor.numFields,ctor.rhs⟩ : RuleRecord) = some item)
            subst item
            exact .inr ⟨m,memMember,ctor,hc,rfl,rfl,rfl,rfl⟩
        exact carry (ordinary.recItem _ _ _ _ _ row).2
      · exact prior (step.sourceTypes rec hm item (List.mem_iff_getElem?.mpr ⟨_,hi⟩))

private theorem nestedPins {p : PublicBlock} {Γ : Context} {roles : Roles}
    (prev : FreshPins Γ) : FreshPins (p.published Γ roles) := by
  intro i vacant
  have old := familyPins (b := p.original) (roles := roles) prev i
    (fun _ _ _ h => vacant _ _ _ (.inl h))
  have miss : p.auxiliary.find? (fun r => r.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro r mem hit
    exact vacant _ _ 0 (.inr ⟨rfl,r,mem,beq_iff_eq.mp hit,rfl,rfl⟩)
  simpa only [PublicBlock.published, PublicBlock.auxTypes, miss, Option.map_none, Option.getD_none] using old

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
  | nested _ _ _ _ _ step ih =>
    exact ⟨nestedOwners step ih.1, step.publication.symm ▸ nestedPins ih.2⟩

end VLean.TermAdmission
