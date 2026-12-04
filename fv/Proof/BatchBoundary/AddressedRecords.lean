import Proof.AdmissionSoundness.PointPrefix
import Proof.BatchBoundary.PointIdentity

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

theorem batchNameAt (s : Store) (name : Value → ConLeche.Name) (i : Cell) :
    (batchNames s name).constant i.val = name (s.slot i).address := by
  change name (s.slot (Fin.ofNat _ i.val)).address = _
  rw [Fin.ofNat_val_eq_self]

theorem addressedRecord (s : Store) (name : Value → ConLeche.Name) (i : Cell) :
    pointRecordAt s (batchNames s name) i = batchRecord s name i := by
  simp only [pointRecordAt, batchRecord, batchTemplate, batchNameAt]

theorem batchRecordVal (s : Store) (name : Value → ConLeche.Name) (i : Cell) :
    (batchRecord s name i).toConstantVal = ⟨name (s.slot i).address,formals s i,
      batchTemplate s name i (s.slot i).ty⟩ := by
  rw [← addressedRecord,pointRecordAt_val,batchNameAt]
  rfl

theorem batchRecordName (s : Store) (name : Value → ConLeche.Name) (i : Cell) :
    (batchRecord s name i).name = name (s.slot i).address :=
  congrArg ConLeche.ConstantVal.name (batchRecordVal s name i)

end VLean.AdmissionSoundness
