import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Names
import Proof.K.Family.Relative.Reads
import Proof.K.Slot.FamilyIds.Address

/-! Address evidence for the six reserved families. Each has one former.
Local references in their declaration types point to that former. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Core.Admission
open K.History (Assignment)
open K.Slot.FamilyIds (Exposes)

def Ref (log : Log) (ids : Assignment) (former : J0.Digest) (d : J0.Digest) (i : Nat) : Prop :=
  (Absorb log J0.zero [[60,0,0,0,0,0,0,0]] d ∧ i = ids.slot former) ∨
  (((K.Expressions.blocks log d).headD []).head? ≠ some 60) ∧ i = ids.slot d

structure MemberSpec (log : Log) (ids : Assignment) (former addr : J0.Digest)
    (ps : List ConLeche.Name) (record : ConLeche.Name × ConLeche.Expr) (header : J0.Digest) : Prop where
  name : ids.name (ids.slot addr) = record.1
  reading : ∃ info name ty e, Exposes log addr info ∧ Absorb log J0.zero [header, name, ty] info ∧
    Family.Relative.Reads log (Ref log ids former) ty e ∧
    Reserved.namedTerm (fun i => some (ids.name i)) ps e = record.2

structure Description (log : Log) (ids : Assignment) (bound : J0.Digest)
    (id : Reserved.FamilyIdentity) (addr : J0.Digest) : Prop where
  former : Absorb log J0.zero [address![54,0,0,0], bound] addr
  dims : ∃ root interfaces spec, ∃ u np : F,
    Absorb log J0.zero [[58,0,0,0,0,0,0,0], root, interfaces] bound ∧
    Absorb log J0.zero [[52,u,np,1,0,0,0,0], spec] root ∧
    id.levelParams.length = u.val ∧ id.numParams = np.val
  identity : (Reserved.familyRecord id.former.1).orElse
    (fun _ => Reserved.generatedFamilies.lookup id.former.1) = some id
  entry : ∃ u np ni nc flag : F, nc.val = id.constructors.length ∧
    MemberSpec log ids addr addr id.levelParams id.former [68,u,np,ni,nc,flag,0,0]
  constructors : ∀ j v, id.constructors[j]? = some v →
    ∃ a : J0.Digest, Absorb log J0.zero [address![54,1,0,ofNat j], bound] a ∧
      ∃ header, MemberSpec log ids addr a id.levelParams v header

def described (log : Log) (ids : Assignment) (bound : J0.Digest) : Prop :=
  ∃ id addr, Description log ids bound id addr

def reservedRoots : List Nat := [613, 668, 7030, 2996, 837, 3071]

end VLean.EndToEnd.ReservedNames
