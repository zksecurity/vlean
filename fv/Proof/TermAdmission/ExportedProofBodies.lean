/- A check on the proof witness's data, including the theorem values that
   authentication deliberately omits from the address identity. -/
import Proof.TermAdmission.HistoryNames
import Spec.TermAdmission.Translation

set_option autoImplicit false
namespace VLean.TermAdmission.ExportedProofBodies
open Core Core.Admission

def theoremBodiesMatch (history : List Declaration) (source : Array ConLeche.Declaration) : Bool :=
  let names : Reserved.History := fun i => (historyEntries history).lookup i
  history.all fun d => match d with
  | .point p => match p.value with
    | .theoremDecl v => source.toList.any fun decl => match decl with
      | .thmDecl cv body =>
        Reserved.matchesType names ⟨p.index,p.name,p.type⟩ p.universes cv &&
          Reserved.namedTerm names cv.levelParams v == body
      | _ => false
    | _ => true
  | _ => true

end VLean.TermAdmission.ExportedProofBodies
