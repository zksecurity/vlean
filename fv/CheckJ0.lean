/- Differential checks for the concrete J0, J and L verifying keys. Run by verify.py. -/
import Lean.Data.Json
import Proof.J.Generated
import Proof.L.Generated
import VCVio.OracleComp.SimSemantics.SimulateQ

set_option autoImplicit false
open VLean.Swirl VLean.J0.Generated
open VLean.EndToEnd (Block Digest forwardSpec)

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

private structure LinkSamples where
  oracleRows : Array (Array Nat)
  seeds : Array Nat
  cases : List Sample
  deriving Lean.FromJson

private def check (params : Array F) (a : Air) (s : Sample) : Option Bool := do
  let frame : Frame := ⟨s.cur.map ofNat, s.next.map ofNat, s.pv.map ofNat, s.first, s.last⟩
  let value := fun e => (eval params frame e).map Fin.val
  let zeros ← a.zeros.mapM value
  let events ← a.interactions.mapM fun i => do
    return i.bus :: (← value i.count) :: (← i.message.mapM value)
  let actual := (row a params frame).map fun es =>
    es.map fun ((bus, msg), count) => bus :: count.val :: msg.map Fin.val
  let expected := if s.zeros.all (· == 0) then some s.events else none
  return s.air == a.id && zeros == s.zeros && events == s.events && actual == expected

private def checkCases (label : String) (c : Circuit) (params : Array F)
    (counts : List (Nat × Nat)) (cases : List Sample) : IO Unit := do
  unless c.airs.map Air.id == counts.map Prod.fst do
    throw <| IO.userError s!"Unexpected {label} AIR inventory"
  let expected := (c.airs.zip counts).flatMap fun (a, _, n) => List.replicate n a
  unless cases.length == expected.length do
    throw <| IO.userError s!"Unexpected number of {label} test frames"
  for a in expected, s in cases, j in [:cases.length] do
    unless check params a s == some true do
      throw <| IO.userError s!"{label} AIR {a.id}, frame {j} disagrees with Rust"
  IO.println s!"Checked all constraints and interactions on {cases.length} {label} frames"

private def checkJoin (label : String) (c : Circuit) (data : Samples) : IO Unit := do
  unless data.zero == VLean.J0.zero.map Fin.val &&
      data.leaf == (VLean.J0.header VLean.J0.leafTag).map Fin.val &&
      nodeHeader.toList == VLean.J0.header VLean.J0.nodeTag &&
      emptyHeader.toList == VLean.J0.header VLean.J0.emptyTag do
    throw <| IO.userError s!"{label} accumulator headers disagree with Rust"
  unless data.layouts.length == 12 do
    throw <| IO.userError s!"Unexpected number of {label} test layouts"
  let pvs := c.shapes.map fun s => Array.replicate s.arity (0 : F)
  for l in data.layouts do
    let fits := fun width => checkShape {c with maxStackWidth := width} pvs l.heights
    unless fits l.width && !fits (l.width - 1) do
      throw <| IO.userError s!"{label} stacked width disagrees with Rust ({l.width})"
  IO.println s!"Checked {data.layouts.length} {label} layouts"
  let headCount := if label == "J" then 12 else 11
  checkCases label c concreteSetup
    [(0, headCount), (1, 13), (2, 11), (21, 11), (40, 11), (42, 11), (43, 11), (44, 12)]
    data.cases

private def oracleRow (words : Array Nat) : Option (Block × Block) := do
  guard (words.size == 32 && words.all (· < 2013265921))
  let digest (offset : Nat) : Digest :=
    Vector.ofFn fun i : Fin 8 => ofNat words[offset + i.val]!
  return ((digest 0, digest 8), (digest 16, digest 24))

private def replayOracle (rows : Array (Block × Block)) :
    QueryImpl forwardSpec (StateT Nat (Except String)) := fun input => do
  let index ← get
  let some (expected, output) := rows[index]?
    | throw s!"Unexpected L setup query {index}"
  unless expected == input do throw s!"Wrong input for L setup query {index}"
  set (index + 1)
  return output

private def checkLink (data : LinkSamples) : IO Unit := do
  let some rows := data.oracleRows.mapM oracleRow
    | throw <| IO.userError "Malformed L setup oracle transcript"
  let setup := do
    let node ← VLean.EndToEnd.header nodeHeader[0]!
    let empty ← VLean.EndToEnd.header emptyHeader[0]!
    VLean.L.Generated.setupParams node empty
  let (params, count) ← IO.ofExcept ((simulateQ (replayOracle rows) setup).run 0)
  unless count == 6 && count == rows.size && data.seeds.size == 48 &&
      params.map Fin.val == data.seeds && params == VLean.L.Generated.concreteSetup do
    throw <| IO.userError "L setup does not match all six production digests"
  unless params.extract 0 16 == concreteSetup do
    throw <| IO.userError "L node and empty seeds differ from J0"
  let c := VLean.L.Generated.circuit
  checkCases "L" c VLean.L.Generated.concreteSetup
    [(0, 11), (1, 12), (2, 11), (21, 11), (40, 11), (42, 12), (43, 13),
     (44, 11), (45, 11), (46, 13)] data.cases
  for i in [:params.size] do
    let changed := params.modify i (· + 1)
    unless c.airs.any (fun a =>
      data.cases.any fun s => s.air == a.id && check changed a s == some false) do
      throw <| IO.userError s!"No L test frame detects a change to parameter {i}"
  IO.println "Checked six L setup queries and detected changes to each of the 48 parameter limbs"

def main (args : List String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
  match args with
  | [] => checkJoin "J0" circuit (← IO.ofExcept (Lean.fromJson? json))
  | ["--recursive"] =>
    checkJoin "J" VLean.J.Generated.recursiveCircuit.circuit (← IO.ofExcept (Lean.fromJson? json))
  | ["--link"] => checkLink (← IO.ofExcept (Lean.fromJson? json))
  | _ => throw <| IO.userError "usage: lean --run CheckJ0.lean [--recursive | --link]"
