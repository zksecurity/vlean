import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Matching
import Proof.EndToEnd.Readback.Reserved.PointRows

/-! The ordinary declarations whose records are needed by the reserved
checks. Lean.Syntax is authenticated by the separate nested witness. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Core.Admission TermAdmission
open K.History (Assignment)

def scope : List ConLeche.Name :=
  ((dependencies ++ extra ++ recursors).map Prod.snd ++
    children.map (fun x => x.2.2)).erase Reserved.leanSyntaxName

def Covered (ds : List Declaration) : Prop :=
  ∀ {i n}, (i,n) ∈ historyEntries ds → n ∈ scope → canonical ds i = some n

end VLean.EndToEnd.ReservedNames.Catalog
