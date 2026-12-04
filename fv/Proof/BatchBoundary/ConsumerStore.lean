import Proof.AdmissionSoundness.ConversionValidity
import Proof.AdmissionSoundness.ConversionRows

set_option autoImplicit false
namespace VLean.AdmissionSoundness.PointConsumer
open VLean.AdmissionRules VLean.AdmissionSoundness.Conversion

-- The second batch opens the two definitions and two axioms at rank zero.
-- Its theorem and opaque retain their checked local wires.
def slot (i : Cell) : SlotRow :=
  { Conversion.slot i with rank := if i.val < 4 then 0 else (Conversion.slot i).rank }

def store : Store := { Conversion.store with slot := slot }

def available : Fact → Prop
  | .admitted i r => i ∈ slots ∧ 4 ≤ i.val ∧ r = (slot i).rank
  | .constType i u t r => i ∈ slots ∧ u = (slot i).u ∧ t = (slot i).ty ∧ r = (slot i).rank
  | .constValue i v r => i ∈ slots ∧ (slot i).kind = 1 ∧ v = (slot i).value ∧ r = (slot i).rank
  | .exportCore i v => i ∈ slots ∧ 4 ≤ i.val ∧ v = core i
  | f => Conversion.available f

def inputs : Inputs store :=
  { Conversion.inputs with available := available }

def buses : StoreBuses := { Conversion.buses with
  imported := fun i => i ∈ slots ∧ i.val < 4
  exportOccurrence := fun i => i ∈ slots ∧ 4 ≤ i.val }

theorem valid : store.Valid inputs (fun _ => none) buses := by
  let old := Conversion.valid
  have privacy (e : Expr) : store.privateTerm e = Conversion.store.privateTerm e := by
    induction e <;> simp only [Store.privateTerm, *] <;> rfl
  refine { old with
    expressions := ?_
    expressionAxioms := ?_
    expressionPrivacy := fun i f => (privacy _ ▸ old.expressionPrivacy i f)
    slots := ?_
    importedSlots := ?_
    inductiveBatchMode := ?_
    admittedNames := ?_
    exportedPublic := ?_
    admittedRank := ?_ }
  · intro id hi
    have h := old.expressionAxioms id hi
    change id ∈ ids .expr at hi
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h
  · intro id hi
    have h := old.expressions id hi
    refine ⟨?_,h.2⟩
    change id ∈ ids .expr at hi
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.1
  · intro i hi
    obtain ⟨hk,ku,hu,hr,hv,ht,hp,body,noBody,priv,pin,adm⟩ := old.slots i hi
    have pub : store.privateSlot i = false := by
      change i ∈ slots at hi
      simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    refine ⟨hk,ku,hu,?_,hv,ht,hp,body,noBody,?_,pin,?_⟩
    · change Ranged (if i.val < 4 then 0 else (Conversion.slot i).rank)
      split <;> first | exact hr | decide
    · intro h
      rw [pub] at h; contradiction
    · intro ranked
      have late : 4 ≤ i.val := by
        apply Nat.le_of_not_gt
        intro h
        exact ranked (ite_eq_left h)
      exact ⟨⟨hi,late,rfl⟩,trivial⟩
  · intro i hi r
    refine ⟨hi,?_⟩
    apply Nat.lt_of_not_ge
    intro late
    change i ∈ slots at hi
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact of_decide_eq_false rfl late
  · intro i hi r hk
    have bounds := Conversion.trace.ordinary i hi
    change (Conversion.store.slot i).kind ∈ _ at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h <;> rw [h] at bounds <;> contradiction
  · intro i hi hr
    apply old.admittedNames i hi
    intro h
    apply hr
    change (if i.val < 4 then 0 else (Conversion.slot i).rank) = 0
    simp [show (Conversion.slot i).rank = 0 from h]
  · rintro i ⟨hi,h⟩
    change i ∈ ([5,4,3,2,1,0] : List Cell) at hi
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact ⟨List.mem_cons_self,by decide,rfl⟩ | exact ⟨by simp [store,Conversion.store,ids,slots],by decide,rfl⟩ | exact False.elim (of_decide_eq_false rfl h)
  · rintro i r ⟨hi,_,rfl⟩
    exact ⟨hi,rfl⟩

private theorem readCheck {e t r : Cell} (raw : Conversion.available (.check e t r)) :
    inputs.read (.check e t r) := ⟨raw, Conversion.meaning _ raw⟩
private theorem readRed {e t r : Cell} (raw : Conversion.available (.red e t r)) :
    inputs.read (.red e t r) := ⟨raw, Conversion.meaning _ raw⟩
private theorem readEq {e t k r : Cell} (raw : Conversion.available (.defEq e t k r)) :
    inputs.read (.defEq e t k r) := ⟨raw, Conversion.meaning _ raw⟩
private theorem readUnion {a b d e : Cell} (raw : Conversion.available (.axiomUnion a b d e)) :
    inputs.read (.axiomUnion a b d e) := ⟨raw, Conversion.meaning _ raw⟩

private instance (t : Table) (i : Cell) : Decidable (store.stored t i) := inferInstanceAs (Decidable (i ∈ ids t))

local macro "consumerWires" : tactic => `(tactic|
  all_goals first
    | rfl
    | solve | simp [Ranged,Lt28,Store.allStored,store,Conversion.store,ids,slots]
    | solve | simp [Ranged,Lt28,Store.allStored,store,Conversion.store,ids,slots] <;> decide
    | solve | intros; first | apply readCheck | apply readRed | apply readEq | apply readUnion
              all_goals dsimp [Conversion.available]; first | decide | trivial
    | solve | decide
    | (constructor <;> first | trivial | decide +revert)
    | (intro h; exact (h rfl).elim))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem consumerTheorem : Admission store inputs (publications store 4 (core 4)) := by
  apply Admission.adm_thm 4 0 6 5 0 0 3 8 7 10 5 3 9 8 (store.termValue 6)
      (slot 4).address (info 4) (core 4)
  consumerWires

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem consumerOpaque : Admission store inputs (publications store 5 (core 5)) := by
  apply Admission.adm_opaque 5 0 6 5 0 0 3 8 7 10 5 3 9 8 (store.termValue 6) (store.termValue 8)
      (slot 5).address (info 5) (core 5)
  consumerWires

end VLean.AdmissionSoundness.PointConsumer
