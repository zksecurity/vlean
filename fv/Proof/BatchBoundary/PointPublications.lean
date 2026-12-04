import Spec.BatchBoundary.PointPrefix
import Proof.BatchBoundary.AddressedRecords

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

variable {src : Environment} {ds : RecursorRows.Declarations} {E : ConLeche.Env}
variable {s : Store} {name : Value → ConLeche.Name} {i : Cell}

private theorem oneType {c u t r} (h : (source s [i]).constType c u t r) :
    i.val = c ∧ (s.slot i).u.val = u ∧ s.term (s.slot i).ty = t ∧ (s.slot i).rank.val = r := by
  obtain ⟨k,hk,h⟩ := h
  exact List.mem_singleton.mp hk ▸ h

private theorem oneValue {c v r} (h : (source s [i]).constValue c v r) :
    i.val = c ∧ (s.slot i).kind = 1 ∧ s.term (s.slot i).value = v ∧ (s.slot i).rank.val = r := by
  obtain ⟨k,hk,h⟩ := h
  exact List.mem_singleton.mp hk ▸ h

theorem pointAgreementsAfter (ag : Recursive.Agreements src ds (batchNames s name) E)
    (coord : OrdinaryCoordinate src s i)
    (hit : E.find? (name (s.slot i).address) = some (batchRecord s name i)) :
    Recursive.Agreements (publishPoints src s [i]) ds (batchNames s name) E := by
  obtain ⟨noType,noVal,_,op,nat,nc,bc,str,quot⟩ := coord
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩, ag.projection, ag.projectionBodies, ag.structureEta,
    ⟨ag.recursor.recLookup,ag.recursor.ctorLookup,ag.recursor.familyLookup,ag.recursor.itemLookup⟩,
    ⟨ag.recursorDomain.domain⟩, ag.recursorK, ⟨?_,?_⟩, ⟨?_⟩⟩
  · intro c r t k cls pos hi h
    rcases h with old | new
    · exact ag.environment.primitiveLookup _ _ _ _ cls pos hi old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.natOpClass i.val = k at cls
      omega
  · intro c r t v sel h
    rcases h with old | new
    · exact ag.environment.boolCtorLookup _ _ _ _ sel old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.boolCtorAddress i.val = some v at sel
      rw [bc] at sel; contradiction
  · intro c r t v sel h
    rcases h with old | new
    · exact ag.environment.natCtorLookup _ _ _ _ sel old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.natCtorAddress i.val = some v at sel
      rw [nc] at sel; contradiction
  · intro c r t sel h
    rcases h with old | new
    · exact ag.environment.stringLookup _ _ _ sel old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.stringAddress i.val = some _ at sel
      rw [str] at sel; contradiction
  · rintro c u r pin ⟨sel,h⟩
    rcases h with old | new
    · exact ag.environment.stringHead _ _ _ _ ⟨sel,old⟩
    · obtain ⟨rfl,_⟩ := oneType new
      change src.stringAddress i.val = some _ at sel
      rw [str] at sel; contradiction
  · intro c r t sel h
    rcases h with old | new
    · exact ag.environment.natLookup _ _ _ sel old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.natAddress i.val = true at sel
      rw [nat] at sel; contradiction
  · intro c u r t h
    rcases h with old | new
    · exact ag.environment.typeLookup _ _ _ _ old
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := oneType new
      rw [batchNameAt]
      refine ⟨_,hit,?_,?_,?_⟩ <;> rw [batchRecordVal]
      · exact formalLength s i
      · exact formalDistinct s i
      · rfl
  · intro c u r t v ht hv h
    rcases ht with oldT | newT
    · rcases hv with oldV | newV
      · exact ag.environment.definitionLookup _ _ _ _ _ oldT oldV h
      · obtain ⟨rfl,_⟩ := oneValue newV
        exact (noType _ _ _ oldT).elim
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := oneType newT
      rcases hv with oldV | newV
      · exact (noVal _ _ oldV).elim
      · obtain ⟨_,kind,rfl,_⟩ := oneValue newV
        rw [batchNameAt]
        refine ⟨⟨name (s.slot i).address,formals s i,batchTemplate s name i (s.slot i).ty⟩,.abbrev,?_⟩
        simpa only [batchRecord,kind,↓reduceIte,batchTemplate] using hit
  · rintro c p ⟨cls,addr,h⟩
    rcases h with old | new
    · exact ag.quotientLift.liftLookup _ _ ⟨cls,addr,old⟩
    · obtain ⟨rfl,_⟩ := oneType new
      change src.quotAddress i.val = some _ at addr
      rw [quot] at addr; contradiction
  · rintro c p ⟨cls,addr,h⟩
    rcases h with old | new
    · exact ag.quotientLift.mkLookup _ _ ⟨cls,addr,old⟩
    · obtain ⟨rfl,_⟩ := oneType new
      change src.quotAddress i.val = some _ at addr
      rw [quot] at addr; contradiction
  · intro c p cls addr h
    rcases h with old | new
    · exact ag.quotientInd.indLookup _ _ cls addr old
    · obtain ⟨rfl,_⟩ := oneType new
      change src.quotAddress i.val = some _ at addr
      rw [quot] at addr; contradiction

theorem pointScopeAfter (scope : PublicationScope src ds fun c => (E.find? ((batchNames s name).constant c)).isSome = true)
    (hit : E.find? (name (s.slot i).address) = some (batchRecord s name i)) :
    PublicationScope (publishPoints src s [i]) ds fun c => (E.find? ((batchNames s name).constant c)).isSome = true := by
  refine { scope with constType := ?_, constValue := ?_ }
  · rintro c u t r (h | h)
    · exact scope.constType _ _ _ _ h
    · rw [← (oneType h).1,batchNameAt,hit]; rfl
  · rintro c v r (h | h)
    · exact scope.constValue _ _ _ h
    · rw [← (oneValue h).1,batchNameAt,hit]; rfl

end VLean.AdmissionSoundness
