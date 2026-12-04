import Proof.BatchBoundary.PointCore
import Proof.BatchBoundary.PointHistory
import Proof.CoreSoundness.AgreementConstruction

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.AdmissionRules.Boundary VLean.Core VLean.CoreSoundness

private theorem typeEnabled {i u t : Cell} {s : Slot} {o : Opening}
    (h : PublishedMessage i s o (.fact (.constType i u t 0))) : o.bindType = true := by
  cases h with
  | fact step => cases step; assumption

private theorem valueEnabled {i v : Cell} {s : Slot} {o : Opening}
    (h : PublishedMessage i s o (.fact (.constValue i v 0))) : o.bindValue = true := by
  cases h with
  | fact step => cases step; assumption

theorem rebasePointImports {V : Type _} [ConLeche.SetTheory V] {s : Store} {j : Inputs s}
    {b : StoreBuses} {ports : Ports} {ins outs : List Occurrence} {st : Statement}
    (base : ModelledPrefix V) (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (rows : StoreRows s j b ports ins outs st)
    (ordinary : ∀ i, s.stored .slot i → (s.slot i).kind.val ≤ 3)
    (linked : ∀ i v, Occurrence.declaration i v ∈ ins → CertifiedPoint V name a base v) :
    Recursive.Agreements (importSource s j) RecursorRows.emptyDeclarations (batchNames s name) base.env ∧
    PublicationScope (importSource s j) RecursorRows.emptyDeclarations
      fun c => (base.env.find? ((batchNames s name).constant c)).isSome = true := by
  classical
  have opened {i f} (owner : importOwner f = some i) (rank : (s.slot i).rank = 0)
      (read : j.available f) : ∃ d : PointEntry, ∃ o : Opening,
        d.Installed V name a base.env base.model.M ∧
        PublishedMessage i (slotView s i) o (.fact f) ∧
        (s.slot i).address = d.address ∧ (s.slot i).kind = (d.store.slot d.slot).kind ∧
        (s.slot i).u = (d.store.slot d.slot).u ∧
        (o.bindType = true → s.termValue (s.slot i).ty = d.store.termValue (d.store.slot d.slot).ty) ∧
        (o.bindValue = true → (s.slot i).kind = 1 ∧ s.termValue (s.slot i).value = d.store.termValue (d.store.slot d.slot).value) := by
    obtain ⟨v,o,pub,step⟩ := rows.factOrigin f i owner rank read
    obtain ⟨mem,opening,_⟩ := rows.openingRow i v o pub
    obtain ⟨idx,hidx⟩ := List.mem_iff_getElem?.mp mem
    have stored := (rows.imports.2 idx _ hidx).1.1
    obtain ⟨d,hv,h⟩ := linked i v mem
    exact ⟨d,o,h,step,pointInterface d hv (ordinary _ stored) opening⟩
  have agree : EnvironmentAgreement (importSource s j) (batchNames s name) base.env := by
    constructor
    · intro _ _ _ k cls _ _; change 0 = k at cls; omega
    · intro _ _ _ _ h; contradiction
    · intro _ _ _ _ h; contradiction
    · intro _ _ _ h; contradiction
    · rintro _ _ _ _ ⟨h,_⟩; contradiction
    · intro _ _ _ h; contradiction
    · rintro _ _ _ _ ⟨i,rfl,rank,rfl,rfl,rfl,read⟩
      obtain ⟨d,o,installed,step,addr,_,u,ty,_⟩ := opened rfl rank read
      rw [batchNameAt,addr]
      refine ⟨_,installed.1,?_,?_,?_⟩ <;> rw [batchRecordVal]
      · rw [u]; apply formalLength
      · apply formalDistinct
      · have eq := batchTemplatesEqual name u (ty (typeEnabled step))
        have ps : formals s i = formals d.store d.slot := by simp only [formals,u]
        simpa only [batchTemplate,ps] using eq.symm
    · rintro _ _ _ _ _ _ ⟨i,rfl,rank,rfl,rfl,read⟩ _
      obtain ⟨d,o,installed,step,addr,hk,u,_,body⟩ := opened rfl rank read
      obtain ⟨kind,hb⟩ := body (valueEnabled step)
      have hd : (d.store.slot d.slot).kind = 1 := hk ▸ kind
      have eq := batchTemplatesEqual name u hb
      have ps : formals s i = formals d.store d.slot := by simp only [formals,u]
      rw [batchNameAt,addr]
      refine ⟨⟨name d.address,formals d.store d.slot,batchTemplate d.store name d.slot (d.store.slot d.slot).ty⟩,.abbrev,?_⟩
      have lookup := installed.1
      rw [batchRecord,if_pos hd,← eq] at lookup
      simpa only [PointEntry.address,batchTemplate,ps] using lookup
  refine ⟨emptyAgreement agree (fun _ _ _ _ h => h) (fun _ => rfl),?_⟩
  constructor
  · intro c u t r h
    obtain ⟨ci,hit,_⟩ := agree.typeLookup c u r t h
    rw [hit]; rfl
  · rintro _ _ _ ⟨i,rfl,rank,_,_,read⟩
    obtain ⟨d,_,installed,_,addr,_⟩ := opened rfl rank read
    rw [batchNameAt,addr,installed.1]; rfl
  all_goals intros; contradiction

end VLean.AdmissionSoundness
