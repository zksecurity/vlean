import Spec.BatchBoundary.PointPrefix
import Proof.BatchBoundary.AddressedRecords
import Proof.AdmissionSoundness.PrefixAgreement

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

variable {d : PointEntry} {reserved buses} {src : Environment} {ds : RecursorRows.Declarations}

theorem pointFormationAt (valid : d.store.Valid d.inputs reserved buses)
    (bridge : PointReadsAt d.store d.inputs d.slot src ds) :
    ∃ T u, Checked.Check src ds (d.store.term (d.store.slot d.slot).ty) T ∧
      (T = .sort u ∨ Checked.Red src ds T (.sort u)) ∧ ((d.store.slot d.slot).kind = 2 → u.isZero = true) := by
  obtain ⟨S,sortId,l,hs,hk,hx,hl,hzero,⟨q,lt,check⟩,red⟩ :=
    (readPointFormation d.ordinary d.admission).reads
  have view := (valid.expressions sortId hs).1
  simp only [Store.exprView,hk] at view
  have out : d.store.term sortId = .sort (d.store.decodeLevel l) := hx ▸ view.2
  refine ⟨d.store.term S,d.store.decodeLevel l,(bridge q lt).1 _ _ check,?_,?_⟩
  · by_cases eq : S = sortId
    · exact Or.inl (eq ▸ out)
    · obtain ⟨r,lt,step⟩ := red eq
      exact Or.inr (out ▸ (bridge r lt).2.1 _ _ step)
  · intro thm
    have bit := (valid.levels l hl).2.2.2.1
    rw [hzero thm] at bit
    split at bit <;> first | assumption | contradiction

theorem pointTypingAt (valid : d.store.Valid d.inputs reserved buses)
    (bridge : PointReadsAt d.store d.inputs d.slot src ds) :
    Typing src ds (d.store.term (d.store.slot d.slot).ty) (d.store.term (d.store.slot d.slot).value)
      ((d.store.slot d.slot).kind ≠ 0) := by
  obtain ⟨T,u,ct,rt,_⟩ := pointFormationAt (d := d) valid bridge
  refine ⟨⟨T,u,ct,rt⟩,?_⟩
  intro h
  obtain ⟨_,U,⟨q,lt,check⟩,he⟩ := (readPoint d.ordinary d.admission).body h
  refine ⟨_,(bridge q lt).1 _ _ check,?_⟩
  by_cases eq : U = (d.store.slot d.slot).ty
  · exact Or.inl (congrArg d.store.term eq)
  · obtain ⟨r,lt,step⟩ := he eq
    exact Or.inr ((bridge r lt).2.2 _ _ step)

theorem pointProofValue {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (name : Value → ConLeche.Name)
    (ag : Recursive.Agreements src ds (batchNames d.store name) E)
    (valid : d.store.Valid d.inputs reserved buses) (stored : d.store.stored .slot d.slot)
    (bridge : PointReadsAt d.store d.inputs d.slot src ds) (thm : (d.store.slot d.slot).kind = 2)
    (vs : List Nat) :
    evalS m.M (ConLeche.Level.assign (formals d.store d.slot) vs)
      (batchTemplate d.store name d.slot (d.store.slot d.slot).value) = pt := by
  have nz : (d.store.slot d.slot).kind ≠ 0 := by rw [thm]; decide
  obtain ⟨T,u,ct,rt,hz⟩ := pointFormationAt (d := d) valid bridge
  have typed := pointTypingAt (d := d) valid bridge
  have bds e (select : e = (d.store.slot d.slot).ty ∨
      (d.store.slot d.slot).hasValue = 1 ∧ e = (d.store.slot d.slot).value) :=
    namedTemplateBounds valid stored select (batchNames d.store name) _ (formalLength d.store d.slot)
  have ht := bds _ (Or.inl rfl)
  have hv := bds _ (Or.inr ⟨((readPoint d.ordinary d.admission).body nz).1,rfl⟩)
  exact proofBodyAtZero m (prefixFormals ag _) ct rt (hz thm)
    ⟨typed.formation, fun _ => typed.body nz⟩ ht.1 ht.2.1 hv.1 hv.2.1 _

end VLean.AdmissionSoundness
