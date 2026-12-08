import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.TermAdmission.OwnershipBase

/-!
# The relaxed certificate preserves the owners and the fresh pins

The old nested owners' preservation reads the private step's `sourceTypes`: an auxiliary rule's key is a
prior constructor. The relaxed certificate has the same fact from `auxRules`: the auxiliary recursor's rule
keys are the constructors of a source group's member, whose constructor data the preceding context holds,
and the owners of that context type every constructor with data. The publication is unmarked,
`p.published before roles`: no hidden slot is marked private.

* `relaxedOwners`: `OwnersTyped before → OwnersTyped (p.published before roles)`;
* `relaxedPins`: `FreshPins before → FreshPins (p.published before roles)`;
* `relaxedOwned`: both, at `after` of a relaxed certificate.

The ordinary-family pieces are copies of the private ones of `Ownership`, with no change.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.RelaxedOwnership
open VLean.TermAdmission Core Core.Admission Core.Families
open Core.Families.Nested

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

/-- Absence of a published type excludes old operand-independent literal pins at an index. -/
private theorem familyPins {Γ : Context} (prev : FreshPins Γ) {b : Block} {roles : Roles} :
    FreshPins (published roles Γ b) := by
  intro i vacant
  have old := prev i (fun _ _ _ h => vacant _ _ _ (.inl h))
  have miss : b.entries.find? (fun e => e.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro e mem hit
    exact vacant _ _ 0 (.inr ⟨e,mem,beq_iff_eq.mp hit,rfl,rfl⟩)
  simpa only [published,withTypes,miss,Option.map_none,Option.getD_none] using old


private theorem pinsOfNested {p : PublicBlock} {Γ : Context} {roles : Roles}
    (prev : FreshPins Γ) : FreshPins (p.published Γ roles) := by
  intro i vacant
  have old := familyPins (b := p.original) (roles := roles) prev i
    (fun _ _ _ h => vacant _ _ _ (.inl h))
  have miss : p.auxiliary.find? (fun r => r.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro r mem hit
    exact vacant _ _ 0 (.inr ⟨rfl,r,mem,beq_iff_eq.mp hit,rfl,rfl⟩)
  simpa only [PublicBlock.published, PublicBlock.auxTypes, miss, Option.map_none, Option.getD_none] using old


section Relaxed
variable {roles : Roles} {annotations : Nat → Option Nat} {groups : List SourceGroup} {before : Context}
  {p : PublicBlock} {src : PublicCheck.Sources before groups} {w : PublicCheck.RelaxedWitness}
  {after : Context}

/-- An auxiliary rule's key is a constructor of a source member whose constructor data the preceding
context holds, so the owners type it. -/
theorem auxKeyTyped (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
    (old : OwnersTyped before) {rec : RecursorRecord} (hm : rec ∈ p.auxiliary) {j : Nat}
    {item : RuleRecord} (hi : rec.rules[j]? = some item) : HasType before item.ctor := by
  obtain ⟨g, -, m, -, dom, body, us, args, -, -, -, hmap, hdata⟩ := cert.auxRules rec hm
  have hj : (rec.rules.map (·.ctor))[j]? = some item.ctor := by
    rw [List.getElem?_map, hi]; rfl
  rw [hmap, List.getElem?_map] at hj
  obtain ⟨k, hk, hkc⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨q, hq⟩ := hdata j item k hi hk
  have := old.ctorData _ _ _ _ hq
  rw [← hkc]
  exact this

theorem relaxedOwners (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
    (old : OwnersTyped before) : OwnersTyped (p.published before roles) := by
  let O := published roles before p.original
  let N := p.published before roles
  have ordinary : OwnersTyped O := familyOwners old roles p.original
  have carry {i} (h : HasType O i) : HasType N i := by
    obtain ⟨u,t,q,ht⟩ := h; exact ⟨u,t,q,.inl ht⟩
  have prior {i} (h : HasType before i) : HasType N i :=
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
      · exact prior (auxKeyTyped cert old hm hi)

theorem relaxedPins {Γ : Context} (prev : FreshPins Γ) : FreshPins (p.published Γ roles) :=
  pinsOfNested prev

/-- **The relaxed step preserves the owners and the fresh pins.** -/
theorem relaxedOwned (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
    (old : OwnersTyped before ∧ FreshPins before) : OwnersTyped after ∧ FreshPins after := by
  rw [cert.publication]
  exact ⟨relaxedOwners cert old.1, relaxedPins old.2⟩

end Relaxed

end VLean.TermAdmission.RelaxedOwnership
