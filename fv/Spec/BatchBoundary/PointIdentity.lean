import Spec.AdmissionSoundness.Declarations

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

/-- All batches in a finite run use the same list of declaration addresses.
For registered addresses the first occurrence determines a distinct numeric
name. Repeated occurrences of the same address select that same name. -/
def addressName (addresses : List Value) (address : Value) : ConLeche.Name :=
  .num .anonymous (addresses.idxOf address)

def batchNames (s : Store) (name : Value → ConLeche.Name) : Names where
  constant i := name (s.slot (Fin.ofNat _ i)).address
  levelParam := ConLeche.Name.num .anonymous

def batchTemplate (s : Store) (name : Value → ConLeche.Name) (i e : Cell) : ConLeche.Expr :=
  term (declarationNames (batchNames s name) (formals s i)) id (s.term e)

/-- A theorem publishes only its type. An opaque publishes its type and is
interpreted by its checked body, with no unfolding equation in the environment. -/
def batchRecord (s : Store) (name : Value → ConLeche.Name) (i : Cell) : ConLeche.ConstantInfo :=
  let slot := s.slot i
  let cv := ⟨name slot.address, formals s i, batchTemplate s name i slot.ty⟩
  if slot.kind = 1 then .defnInfo cv (batchTemplate s name i slot.value) .abbrev
  else if slot.kind = 2 then .thmInfo cv else .axiomInfo cv

end VLean.AdmissionSoundness
