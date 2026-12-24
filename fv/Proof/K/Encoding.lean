/- Decodes the key export to the frozen SWIRL row model. Expression references
are backward DAG indices, and constraints and interactions retain VK order. -/
import Spec.Swirl.Recursive

set_option autoImplicit false
namespace VLean.K
open Swirl

private abbrev Read := StateT Nat Option

private def digit (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 90 then some (n - 55)
  else if 97 ≤ n && n ≤ 122 then some (n - 61)
  else if n == 45 then some 62
  else if n == 95 then some 63
  else none

private def readNat (data : ByteArray) : Read Nat := do
  let mut value := 0
  let mut factor := 1
  -- Exporter operands fit in a Rust usize. A u64 uses at most 13 digits.
  for _ in [:13] do
    let pos ← get
    let d ← liftM (data[pos]? >>= digit)
    set (pos + 1)
    value := value + (d % 32) * factor
    if d < 32 then
      return value
    factor := factor * 32
  failure

private def readRef (data : ByteArray) (nodes : Array Expr) : Read Expr := do
  liftM (nodes[← readNat data]?)

private def readRefs (data : ByteArray) (nodes : Array Expr) : Read (List Expr) := do
  let size ← readNat data
  let mut result := #[]
  for _ in [:size] do
    result := result.push (← readRef data nodes)
  return result.toList

/-- A setup replacement identifies the exact VK node and its expected concrete
literal. The decoder changes only that leaf and preserves all its DAG uses.
The caller supplies the slot inventory and the corresponding setup values. -/
structure SetupSlot where
  node : Nat
  expected : F
  param : Nat

private def readNode (data : ByteArray) (nodes : Array Expr)
    (slot : Option SetupSlot) : Read Expr := do
  let tag ← readNat data
  if let some replacement := slot then
    guard (tag == 0)
    guard ((← readNat data) == replacement.expected.val)
    return .param replacement.param
  match tag with
  | 0 => do
    let n ← readNat data
    guard (n < 2013265921)
    return .lit (ofNat n)
  | 1 => return .cur (← readNat data)
  | 2 => return .next (← readNat data)
  | 3 => return .pv (← readNat data)
  | 4 => return .first
  | 5 => return .last
  | 6 => return .transition
  | 7 => return .add (← readRef data nodes) (← readRef data nodes)
  | 8 => return .sub (← readRef data nodes) (← readRef data nodes)
  | 9 => return .mul (← readRef data nodes) (← readRef data nodes)
  | 10 => return .neg (← readRef data nodes)
  | _ => failure

private def readAir (data : ByteArray) (slots : Array SetupSlot) : Read Air := do
  let id ← readNat data
  let size ← readNat data
  let mut nodes := #[]
  let mut slotIdx := 0
  for i in [:size] do
    let slot := slots[slotIdx]?.filter (fun s => s.node == i)
    if slot.isSome then
      slotIdx := slotIdx + 1
    nodes := nodes.push (← readNode data nodes slot)
  -- Duplicated, unsorted or out-of-range slot entries are rejected.
  guard (slotIdx == slots.size)
  let zeros ← readRefs data nodes
  let size ← readNat data
  let mut interactions := #[]
  for _ in [:size] do
    let bus ← readNat data
    let weight ← readNat data
    let count ← readRef data nodes
    let message ← readRefs data nodes
    interactions := interactions.push ⟨bus, message, count, weight⟩
  return ⟨id, zeros, interactions.toList⟩

def decodeAir (chunks : Array String) (slots : Array SetupSlot := #[]) : Option Air := do
  let data := chunks.foldl (fun acc chunk => acc ++ chunk.toUTF8) ByteArray.empty
  let (air, pos) ← (readAir data slots).run 0
  guard (pos == data.size)
  return air

/-- (slots i) lists literal replacements for AIR (i), in ascending node order. -/
def decodeAirs (data : Array (Array String))
    (slots : Nat → Array SetupSlot := fun _ => #[]) : Option (List Air) := do
  let mut airs := #[]
  for i in [:data.size] do
    let chunks ← data[i]?
    let air ← decodeAir chunks (slots i)
    guard (air.id == i)
    airs := airs.push air
  return airs.toList

end VLean.K
