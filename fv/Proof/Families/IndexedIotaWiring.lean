import Proof.Families.IndexedFieldTransfer
import Proof.TermAdmission.PublicFamilyModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- All public equations of the stored indexed recursor read semantically.
The two syntax readings agree, and the minor gives values for the raw
constructor telescope even when its annotations differ. -/
theorem IndexedFrame.familyIotaReads {V : Type _} [ConLeche.SetTheory V]
    {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (family : IndexedMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type)
    (closed : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) (inj : Function.Injective n.constant) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (recursor : E.find? (n.constant member.recursor.index) = some (indexedRecursorInfo b member n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) =
      some (.ctorInfo (member.ctors[j].translate n (familyFormals b.numUniverses))
        b.numParams member.ctors[j].numFields (n.constant member.former.index))) :
    FamilyIotaReads m n b := by
  intro member' present cv k pre major rules found i rule active
  rw [family.single,List.mem_singleton] at present
  subst member'
  have same := Option.some.inj (recursor.symm.trans found)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  have within : i < member.ctors.length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp active).1
  let j : Fin member.ctors.length := ⟨i,within⟩
  have ruleAt : rule = blockRule b n member.ctors[j] := by
    simpa only [j,Fin.getElem_fin,List.getElem?_map,List.getElem?_eq_getElem within,Option.map_some,Option.some.injEq] using active.symm
  subst rule
  obtain ⟨p',p,ph,qh,transfer⟩ := o.publicFieldTransfer family.single family j fc
    (closed _ (List.getElem_mem j.isLt)) rc n inj m old staged
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨io⟩ : Nonempty (IndexedOpening b member member.ctors[j] _ o.params _ n) :=
    cert.opening o.locals_ordered.left.left n inj (closed _ (List.getElem_mem j.isLt))
  obtain ⟨shifted,fields,pds,domains,resolved,depth,ty,sorts,opening,_,mn,_⟩ := cert.shape
  have stored := io.stored
  rw [o.former.paramCount] at stored
  obtain ⟨q',q,sh,th,idx,levels,ps,_,_⟩ := o.publicRead family.single n (List.getElem?_eq_getElem j.isLt)
    hit opening mn (closed _ (List.getElem_mem j.isLt)) stored (by rw [io.storedIndexCount])
  obtain rfl := Option.some.inj (ph.symm.trans sh)
  obtain rfl := Option.some.inj (qh.symm.trans th)
  exact ⟨_,_,_,_,_,_,ph,constructor j,qh,idx,levels,ps,transfer⟩

end VLean.Core.Families
