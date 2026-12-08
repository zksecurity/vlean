import Proof.TermAdmission.StructuralPrelude
import Proof.TermAdmission.Auxiliary

namespace VLean.TermAdmission.StructuralPrelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem authenticated : pointRecordsOK environment = true := by decide

end VLean.TermAdmission.StructuralPrelude
