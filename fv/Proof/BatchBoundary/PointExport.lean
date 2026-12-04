import Proof.BatchBoundary.PointCore
import Proof.BatchBoundary.ExportRecords

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary
open AdmissionSoundness

-- The raw member record and each of the four point addresses have different
-- leading tags. This only uses a local point admission for the slot.
private theorem nonmember {s : Store} {j : Inputs s} {m : MemberPublication} (h : m.Checks s j)
    {w} (kind : (s.slot m.slot).kind.val ≤ 3) (row : Admission s j (publications s m.slot w)) : False := by
  have hp := pointPayloadOfRow kind row
  dsimp only at hp
  rw [← h.slotAddress,h.address] at hp
  contradiction

private def supported (s : Store) (j : Inputs s) : Fact → Prop
  | .exportCore i v => (s.slot i).kind.val ≤ 3 → (∃ w, Admission s j (publications s i w)) →
      Admission s j (publications s i v)
  | _ => True

private def supports (s : Store) (j : Inputs s) (out : List Publication) :=
  ∀ p ∈ out, supported s j p.fact

private theorem nil {s j} : supports s j [] := by simp [supports]
private theorem cons {s j} (x : Publication) (xs : List Publication) :
    supports s j (x :: xs) ↔ supported s j x.fact ∧ supports s j xs := by simp [supports]
private theorem append {s j} (xs ys) : supports s j (xs ++ ys) ↔ supports s j xs ∧ supports s j ys :=
  List.forall_mem_append

private theorem member {s j} {m : MemberPublication} (h : m.Checks s j) : supports s j (m.outputs s) := by
  simp only [MemberPublication.outputs, cons,nil,supported,and_true,true_and]
  rintro k ⟨_,row⟩
  exact False.elim (nonmember h k row)

private theorem step {s j} {st : DirectStep} {inputs f t n}
    (h : st.Checks s j inputs f t) : supports s j (st.outputs s f n) := by
  simp only [DirectStep.outputs,append,cons,nil,supported,true_and]
  exact member h.memberChecks

local macro "supportOutputs" : tactic => `(tactic|
  simp only [append,cons,nil,supported,and_true,true_and] <;> first
    | assumption | exact member (by assumption) | exact step (by assumption)
    | exact ⟨member (by assumption),member (by assumption)⟩
    | (intro h; rw [‹(Store.slot _ _).kind = _›] at h; exact (of_decide_eq_false rfl h).elim))

private theorem admission {s j out} (h : Admission s j out) : supports s j out := by
  have original := h
  cases h <;> try supportOutputs
  all_goals
    expose_names
    simp only [cons,nil,supported,and_true,true_and]
    intro _ _
    dsimp only [publications]
    rw [‹(s.slot c).kind = _›, ‹(s.slot c).rank = _›]
    first | rwa [← ‹addrDefValue = (s.slot c).address›] | rwa [← ‹addrAxiomValue = (s.slot c).address›]
          | rwa [← ‹addrThmValue = (s.slot c).address›] | rwa [← ‹addrOpaqueValue = (s.slot c).address›]

theorem pointExport {s j i v} (h : ExportProvider s j i v)
    (kind : (s.slot i).kind.val ≤ 3) (localRow : ∃ w, Admission s j (publications s i w)) :
    Admission s j (publications s i v) := by
  obtain ⟨out,mem,provider⟩ := h
  have all : supports s j out := by
    rcases provider with adm | ⟨_,direct⟩ | family | nested
    · exact admission adm
    · cases direct <;> first | exact step (by assumption) | supportOutputs
    · cases family <;> supportOutputs
    · cases nested <;> supportOutputs
  exact all _ mem kind localRow

end VLean.AdmissionRules.Boundary
