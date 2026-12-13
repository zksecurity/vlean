/- Differential test for the concrete J0 verifying key. Run by verify.py. -/
import Lean.Data.Json
import Spec.J0.Generated

set_option autoImplicit false
open VLean.Swirl VLean.J0.Generated

private structure Sample where
  air : Nat
  cur : Array Nat
  next : Array Nat
  pv : Array Nat
  first : Bool
  last : Bool
  zeros : List Nat
  events : List (List Nat)
  deriving Lean.FromJson

private def check (a : Air) (s : Sample) : Option Bool := do
  let frame : Frame := ⟨s.cur.map ofNat, s.next.map ofNat, s.pv.map ofNat, s.first, s.last⟩
  let value := fun e => (eval concreteSetup frame e).map Fin.val
  let zeros ← a.zeros.mapM value
  let events ← a.interactions.mapM fun i => do
    return i.bus :: (← value i.count) :: (← i.message.mapM value)
  return s.air == a.id && zeros == s.zeros && events == s.events

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let cases : List Sample ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
  let expected := circuit.airs.flatMap (List.replicate 10)
  unless cases.length == expected.length do
    throw <| IO.userError "Unexpected number of J0 test frames"
  for a in expected, s in cases, j in [:cases.length] do
    unless check a s == some true do
      throw <| IO.userError s!"J0 AIR {a.id}, sample {j % 10} disagrees with Rust"
  IO.println s!"Checked all constraints and interactions on {cases.length} J0 frames"
