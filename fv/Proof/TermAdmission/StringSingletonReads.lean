/- The exported field telescopes determine the recursor types and rules.
These comparisons check the records actually installed by the accepted stream. -/
import Proof.TermAdmission.StringCertificatePrelude
import Proof.TermAdmission.CertificateSingletonReplay

set_option autoImplicit false
namespace VLean.TermAdmission.StringCertificate
open ConLeche ConLeche.Model
open CertificateSingleton

def newPins : List Pin :=
  [.array,.fin,.pow,.natPow,.bitVec,.uint8,.uint32,.byteArray,.char,.string,.utf8]

set_option maxRecDepth 100000 in
theorem checked (p : Pin) (mem : p ∈ newPins) : Checked p environment := by
  cases p <;> simp [newPins] at mem
  all_goals
    refine ⟨by decide,by decide,by decide,by decide,by decide,
      ⟨by decide,rfl,rfl,rfl,rfl,rfl,by decide⟩,?_⟩
    intro E keeps
    exact Pin.reads _ keeps (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem hpowReads : ArithmeticClassPin.hpow.Reads environment :=
  ArithmeticClassPin.reads_of_OK (by decide)

end VLean.TermAdmission.StringCertificate
