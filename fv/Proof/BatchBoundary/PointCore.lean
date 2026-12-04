import Spec.BatchBoundary.PointBatch
import Proof.BatchBoundary.AddressedRecords

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.AdmissionRules.Boundary

private def infoPayload : Value → Option (Cell × Cell × Value × Option Value)
  | .snoc (.start .infoAxiom [u]) t => some (0,u,t,none)
  | .snoc (.snoc (.start .infoDef [u]) t) v => some (1,u,t,some v)
  | .snoc (.start .infoThm [u]) t => some (2,u,t,none)
  | .snoc (.snoc (.start .infoOpaque [u]) _) t => some (3,u,t,none)
  | _ => none

private def corePayload : Value → Option (Value × Cell × Cell × Value × Option Value)
  | .snoc (.snoc (.snoc (.start .core []) a) info) _ =>
      (infoPayload info).map fun x => (a,x)
  | _ => none

private theorem publishedPayload {s : Store} {j : Inputs s} {i : Cell} {v : Value}
    (kind : (s.slot i).kind.val ≤ 3) (row : Admission s j (publications s i v)) :
    let c := s.slot i
    corePayload v = some (c.address,c.kind,c.u,s.termValue c.ty,
      if c.kind = 1 then some (s.termValue c.value) else none) := by
  dsimp only
  have head : (publications s i v).head?.map Publication.fact = some (.address i (s.slot i).address) := rfl
  have next : (publications s i v)[1]?.map Publication.fact = some (.exportCore i v) := by
    rfl
  generalize he : publications s i v = out at row head next
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
  all_goals try (rw [‹(s.slot _).kind = _›] at kind; exact (of_decide_eq_false rfl kind).elim)
  all_goals
    injection next with eq
    injection eq with hcore
    subst v
    expose_names
    rw [‹coreValue = Value.record .core _ _›]
    first
      | rw [‹infoAxiomValue = Value.record .infoAxiom _ _›]
      | rw [‹infoDefValue = Value.record .infoDef _ _›]
      | rw [‹infoThmValue = Value.record .infoThm _ _›]
      | rw [‹infoOpaqueValue = Value.record .infoOpaque _ _›]
    rw [‹(s.slot c).kind = _›, ‹s.termValue (s.slot c).ty = _›, ← eqAddr]
    first | rfl | rw [‹s.termValue (s.slot c).value = _›]; rfl

theorem pointAddressOfCore (d e : PointEntry) (same : d.core = e.core) : d.address = e.address := by
  have hd := publishedPayload d.ordinary d.admission
  dsimp only at hd
  rw [same,publishedPayload e.ordinary e.admission] at hd
  exact ((Prod.mk.inj (Option.some.inj hd)).1).symm

theorem pointInterface {s : Store} {i : Cell} {o : Opening} {v : Value}
    (d : PointEntry) (hcore : d.core = v) (point : (s.slot i).kind.val ≤ 3)
    (opened : ImportOpening (storeColumns s) i o v) :
    (s.slot i).address = d.address ∧ (s.slot i).kind = (d.store.slot d.slot).kind ∧
    (s.slot i).u = (d.store.slot d.slot).u ∧
    (o.bindType = true → s.termValue (s.slot i).ty = d.store.termValue (d.store.slot d.slot).ty) ∧
    (o.bindValue = true → (s.slot i).kind = 1 ∧ s.termValue (s.slot i).value = d.store.termValue (d.store.slot d.slot).value) := by
  classical
  obtain ⟨col,h,_,hk,_,_,hv,bt,bv⟩ := opened
  simp only [storeColumns] at h bt bv
  split at h <;> simp only [reduceCtorEq,Option.some.injEq] at h
  subst col
  have key := publishedPayload d.ordinary d.admission
  dsimp only at key
  simp only [hcore,hv] at key
  have getTy (on : o.bindType = true) : s.termValue (s.slot i).ty = o.type := by
    have := bt on
    split at this <;> simp only [Option.some.injEq,reduceCtorEq] at this
    exact this
  have getBody {body : Value} (h : o.fields = .definition body) (on : o.bindValue = true) :
      s.termValue (s.slot i).value = body := by
    obtain ⟨x,eq,_,hit⟩ := bv on
    rw [h] at eq
    cases eq
    split at hit <;> simp only [Option.some.injEq,reduceCtorEq] at hit
    exact hit
  change (s.slot i).kind = o.fields.kind at hk
  cases fields : o.fields <;> rw [fields] at hk
  all_goals try (rw [hk] at point; exact (of_decide_eq_false rfl point).elim)
  all_goals try (rename_i p; cases p <;> rw [hk] at point <;> exact (of_decide_eq_false rfl point).elim)
  all_goals
    simp only [Opening.core,fields,Fields.info,slotView,Value.record,List.foldl,
      corePayload,infoPayload,Option.map,Option.some.injEq,Prod.mk.injEq] at key
    obtain ⟨addr,kind,arity,ty,body⟩ := key
    refine ⟨addr,hk.trans kind,arity,fun on => (getTy on).trans ty,?_⟩
    intro on
    first
      | obtain ⟨x,eq,_⟩ := bv on; rw [fields] at eq; contradiction
      | exact ⟨hk,(getBody fields on).trans (Option.some.inj (by simpa [← kind] using body))⟩

end VLean.AdmissionSoundness
