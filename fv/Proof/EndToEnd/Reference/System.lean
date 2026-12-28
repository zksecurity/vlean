import Proof.EndToEnd.Reference.Recursive
import Proof.EndToEnd.Encoder
import Proof.K.Setup

/-! The system in the end-to-end challenge. Decode the fixed kernel export
before sampling, and use the same oracle for setup and claim encoding. -/

set_option autoImplicit false
namespace VLean.EndToEnd

def systemFor (key : Swirl.OracleCircuit) : System where
  circuits := recursiveKeys key
  setup := recursiveSetup K.setupParams
  encode := Encoder.encode
  axiomAddress := Encoder.axiomAddress

/-- Only the hash-parameterized K export is used. A decoder error is a
configuration failure, separate from rejection of a submitted witness. -/
def production : Option System := K.Generated.candidateCircuit.map systemFor

end VLean.EndToEnd
