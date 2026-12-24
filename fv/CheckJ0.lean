/- Differential test for the concrete J0 verifying key. Run by verify.py. -/
import Lean.Data.Json
import Proof.J0.Reference.Generated
import Proof.J0.Reference.Join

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

private structure Layout where
  heights : List (Option Nat)
  width : Nat
  deriving Lean.FromJson

private structure Samples where
  zero : List Nat
  leaf : List Nat
  layouts : List Layout
  cases : List Sample
  deriving Lean.FromJson

private def check (a : Air) (s : Sample) : Option Bool := do
  let frame : Frame := ⟨s.cur.map ofNat, s.next.map ofNat, s.pv.map ofNat, s.first, s.last⟩
  let value := fun e => (eval concreteSetup frame e).map Fin.val
  let zeros ← a.zeros.mapM value
  let events ← a.interactions.mapM fun i => do
    return i.bus :: (← value i.count) :: (← i.message.mapM value)
  let actual := (row a concreteSetup frame).map fun es =>
    es.map fun ((bus, msg), count) => bus :: count.val :: msg.map Fin.val
  let expected := if s.zeros.all (· == 0) then some s.events else none
  return s.air == a.id && zeros == s.zeros && events == s.events && actual == expected

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let data : Samples ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
  unless data.zero == VLean.J0.zero.map Fin.val &&
      data.leaf == (VLean.J0.header VLean.J0.leafTag).map Fin.val &&
      nodeHeader.toList == VLean.J0.header VLean.J0.nodeTag &&
      emptyHeader.toList == VLean.J0.header VLean.J0.emptyTag do
    throw <| IO.userError "J0 accumulator headers disagree with Rust"
  unless data.layouts.length == 12 do
    throw <| IO.userError "Unexpected number of J0 test layouts"
  let pvs := circuit.shapes.map fun s => Array.replicate s.arity (0 : F)
  for l in data.layouts do
    let fits := fun width => checkShape {circuit with maxStackWidth := width} pvs l.heights
    unless fits l.width && !fits (l.width - 1) do
      throw <| IO.userError s!"J0 stacked width disagrees with Rust ({l.width})"
  let cases := data.cases
  let expected := circuit.airs.flatMap fun a =>
    List.replicate (match a.id with | 1 => 13 | 44 => 12 | _ => 11) a
  unless cases.length == expected.length do
    throw <| IO.userError "Unexpected number of J0 test frames"
  for a in expected, s in cases, j in [:cases.length] do
    unless check a s == some true do
      throw <| IO.userError s!"J0 AIR {a.id}, frame {j} disagrees with Rust"
  IO.println s!"Checked {data.layouts.length} layouts and all constraints and interactions on {cases.length} J0 frames"
