/- Executable inventory check for the original and candidate-slot K keys. -/
import Proof.K.Compression.Counts
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Compression

private def checkKey (label : String) (slots : Nat → Array SetupSlot) : IO Unit := do
  let some key := Generated.decodeCircuitChecked slots
    | throw (IO.userError s!"K checked layout decoding failed ({label})")
  let mut total := 0
  let mut gated := 0
  for a in key.circuit.airs do
    for (i, j) in a.interactions.zipIdx do
      if i.bus == key.compressBus then
        total := total + 1
        unless countBit a.zeros i.count do
          throw (IO.userError s!"Missing bit certificate in AIR {a.id}, register {j} ({label})")
        if gatedBit a.zeros i.count then
          gated := gated + 1
  unless total == Generated.compressionRequestSlots && gated == 32 do
    throw (IO.userError s!"Unexpected K compression inventory ({label}): {total} total, {gated} gated")
  unless (Generated.decodeCheckedKernel slots).isSome do
    throw (IO.userError s!"K compression count check failed ({label})")
  IO.println s!"Checked {total} K compression counts, including {gated} gated counts ({label})"

def checkConcrete : IO Unit := do
  checkKey "concrete literals" (fun _ => #[])
  checkKey "candidate slots" Generated.candidateSlots

end VLean.K.Compression

def main : IO Unit := VLean.K.Compression.checkConcrete
