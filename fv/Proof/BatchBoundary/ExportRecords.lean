import Spec.Rules.BatchBoundary

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary
open AdmissionSoundness (QuotientPackage.Part)

private def payload (s : Store) (i : Cell) (v : Value) :=
  ∃ info, v = Value.record .core [] [(s.slot i).address,info,Value.axioms (s.axiomSet (s.slot i).axioms).members]

private def factOK (s : Store) : Fact → Prop
  | .exportCore i v => payload s i v
  | _ => True

private def allOK (s : Store) (xs : List Publication) : Prop := ∀ p ∈ xs, factOK s p.fact

private theorem nilOK (s : Store) : allOK s [] := by simp [allOK]
private theorem consOK (s : Store) (p : Publication) (xs : List Publication) :
    allOK s (p :: xs) ↔ factOK s p.fact ∧ allOK s xs := by simp [allOK]
private theorem appendOK (s : Store) (xs ys : List Publication) : allOK s (xs ++ ys) ↔ allOK s xs ∧ allOK s ys :=
  List.forall_mem_append

private theorem memberOK {s : Store} {j : Inputs s} {m : MemberPublication} (h : m.Checks s j) :
    allOK s (m.outputs s) := by
  simp only [MemberPublication.outputs, consOK,nilOK,factOK,and_true,true_and]
  exact ⟨m.info,h.slotAddress ▸ h.core⟩

private theorem stepOK {s : Store} {j : Inputs s} {st : DirectStep} {inputs f t n}
    (h : st.Checks s j inputs f t) : allOK s (st.outputs s f n) := by
  simp only [DirectStep.outputs,appendOK,consOK,nilOK,factOK,true_and]
  exact memberOK h.memberChecks

private theorem quotOK {s : Store} {i : Cell} {p : AdmissionSoundness.QuotientPackage.Part}
    (addr : (s.slot i).address = AdmissionSoundness.QuotientPackage.memberAddress p)
    (members : (s.axiomSet (s.slot i).axioms).members = []) :
    payload s i (AdmissionSoundness.QuotientPackage.memberCore p) := by
  unfold payload
  rw [addr,members]
  exact ⟨_,rfl⟩

local macro "readOutputs" : tactic => `(tactic|
  simp only [appendOK,consOK,nilOK,factOK,and_true,true_and] <;>
  first | assumption | exact memberOK (by assumption) | exact stepOK (by assumption)
        | exact ⟨memberOK (by assumption),memberOK (by assumption)⟩
        | exact quotOK (by assumption) (by assumption))

set_option maxHeartbeats 2400000 in
private theorem admissionOK {s : Store} {j : Inputs s} {out} (h : Admission s j out) : allOK s out := by
  cases h <;> try readOutputs
  all_goals
    expose_names
    simp only [consOK,nilOK,factOK,and_true,true_and]
    unfold payload
    first
      | exact ⟨infoAxiomValue, (‹addrAxiomValue = (s.slot c).address› ▸ ‹coreValue = Value.record .core _ _›)⟩
      | exact ⟨infoDefValue, (‹addrDefValue = (s.slot c).address› ▸ ‹coreValue = Value.record .core _ _›)⟩
      | exact ⟨infoThmValue, (‹addrThmValue = (s.slot c).address› ▸ ‹coreValue = Value.record .core _ _›)⟩
      | exact ⟨infoOpaqueValue, (‹addrOpaqueValue = (s.slot c).address› ▸ ‹coreValue = Value.record .core _ _›)⟩

theorem providerCore {s : Store} {j : Inputs s} {id : Cell} {v : Value}
    (h : ExportProvider s j id v) : ∃ info, v = Value.record .core []
      [(s.slot id).address,info,Value.axioms (s.axiomSet (s.slot id).axioms).members] := by
  obtain ⟨out,mem,h⟩ := h
  have ok : allOK s out := by
    rcases h with adm | ⟨inputs,direct⟩ | family | nested
    · exact admissionOK adm
    · cases direct <;> first | exact stepOK (by assumption) | readOutputs
    · cases family <;> readOutputs
    · cases nested <;> readOutputs
  exact ok _ mem

end VLean.AdmissionRules.Boundary
