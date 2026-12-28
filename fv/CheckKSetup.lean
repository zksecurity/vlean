import Proof.K.Setup
import VCVio.OracleComp.SimSemantics.SimulateQ

set_option autoImplicit false
namespace VLean.K
open EndToEnd (Block Digest forwardSpec)

private def readRow (line : String) : Option (Block × Block) := do
  let words ← (line.splitOn " ").mapM String.toNat?
  let words := words.toArray
  if words.size != 32 || words.any (· ≥ 2013265921) then none else do
    let digest (offset : Nat) : Digest :=
      Vector.ofFn fun i : Fin 8 => Swirl.ofNat words[offset + i.val]!
    return ((digest 0, digest 8), (digest 16, digest 24))

private def replayOracle (rows : Array (Block × Block)) :
    QueryImpl forwardSpec (StateT Nat (Except String)) := fun input => do
  let index ← get
  let some (expected, output) := rows[index]?
    | throw s!"Unexpected query at replay row {index}"
  unless input == expected do throw s!"Mismatched query at replay row {index}"
  set (index + 1)
  return output

private def runReplay (rows : Array (Block × Block)) : IO (Option (Array Swirl.F)) :=
  match (simulateQ (replayOracle rows) setupParams).run 0 with
  | .error msg => throw (IO.userError msg)
  | .ok (params, count) => do
    unless count == rows.size do throw (IO.userError "Unused oracle rows")
    return params

/-- Change the first limb of one terminal result so all later query inputs remain valid.
This tests each selector independently with a synthetic oracle transcript. -/
private def collide (rows : Array (Block × Block)) (selectors : Array Nat) :
    Option (Array (Block × Block)) := do
  let target ← selectors.find? fun i => !SetupData.steps.any fun (l, r) => i == l || i == r
  let peer ← selectors.find? (· != target)
  let targetRow := target - SetupData.literals.size
  let peerRow := peer - SetupData.literals.size
  let ((left, right), (raw, suffix)) ← rows[targetRow]?
  let ((peerLeft, _), (peerRaw, _)) ← rows[peerRow]?
  let first := peerRaw[0] + peerLeft[0] - left[0]
  return rows.set! targetRow ((left, right), (raw.set 0 first, suffix))

def checkSetup (path : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  let some rows := lines.toArray.mapM readRow | throw (IO.userError "Malformed oracle rows")
  unless (← runReplay rows) == some Generated.concreteParams do
    throw (IO.userError "Setup parameters differ from CandidateSlots")
  for (label, selectors) in
      [("reserved-name", SetupData.reservedNames), ("Nat-primitive", SetupData.natAddresses)] do
    let some altered := collide rows selectors
      | throw (IO.userError s!"No terminal result for {label} collision control")
    unless (← runReplay altered) == none do
      throw (IO.userError s!"Setup accepted colliding {label} selector limbs")
  IO.println s!"Matched {rows.size} forward queries and {Generated.concreteParams.size} signed parameters"
  IO.println "Rejected collisions in each selector table"

end VLean.K

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: SetupCheck ORACLE_ROWS")
  VLean.K.checkSetup path
