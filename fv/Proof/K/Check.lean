/- Differential check of the Lean decoder and frozen row evaluator against
direct production DAG evaluation. Run with `lake env lean --run Proof/K/Check.lean`. -/
import Proof.K.Generated

set_option autoImplicit false
namespace VLean.K
open Swirl

private def word (checksum value : Nat) : Nat :=
  (48271 * checksum + value) % 2147483647

private def checksum (shape : AirShape) (air : Air) : Option Nat := do
  let cur := (List.range shape.commonWidth).toArray.map (fun i => ofNat (i + 1))
  let next := (List.range shape.commonWidth).toArray.map (fun i => -ofNat (i + 2))
  let pv := (List.range shape.arity).toArray.map (fun i => ofNat (37 * i + 11))
  let mut acc := 0
  for (first, last) in [(true, false), (false, false), (false, true)] do
    let field := eval #[] ⟨cur, next, pv, first, last⟩
    acc := word acc air.zeros.length
    for root in air.zeros do
      acc := word acc (← field root).val
    acc := word acc air.interactions.length
    for interaction in air.interactions do
      acc := word acc interaction.bus
      acc := word acc interaction.weight
      acc := word acc (← field interaction.count).val
      acc := word acc interaction.message.length
      for root in interaction.message do
        acc := word acc (← field root).val
  return acc

def checkConcrete : IO Unit := do
  let some key := Generated.concreteCircuit
    | throw (IO.userError "K DAG decoding failed")
  let expected := Generated.sampleChecksums.toArray
  unless expected.size == key.circuit.airs.length do
    throw (IO.userError "K checksum inventory mismatch")
  for air in key.circuit.airs do
    let some shape := key.circuit.shapes[air.id]?
      | throw (IO.userError s!"Missing K shape for AIR {air.id}")
    unless checksum shape air == expected[air.id]? do
      throw (IO.userError s!"K evaluation differs from the Rust DAG at AIR {air.id}")
  IO.println s!"Matched {expected.size} K AIRs on three frames each"

end VLean.K

def main : IO Unit := VLean.K.checkConcrete
