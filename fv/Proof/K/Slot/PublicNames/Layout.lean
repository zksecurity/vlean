import Proof.K.AxiomSets.DigestOrder

/-! Layout checks for slot-store and public-slot-names in the exported K key.
The two AIRs share bus 152 with signed unit counts. -/

set_option autoImplicit false
namespace VLean.K.Slot.PublicNames

open Swirl AxiomSets

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def publicGate : Swirl.Expr := minus (c 0) (c 38)

def provideName : Interaction := ⟨152, c 1 :: words 14, .neg publicGate, 1⟩

def takeName : Interaction := ⟨152, c 1 :: words 2, c 0, 1⟩

def kindGap : Swirl.Expr := .add (k (-4)) (c 7)

def checkSlot (a : Air) : Bool :=
  a.interactions.contains provideName &&
  Compression.countBit a.zeros (c 38) &&
  Compression.countBit a.zeros publicGate &&
  Range.splitMatches a (c 38) kindGap (c 41) (c 42)

/-- Compare the current name at columns 2–9 against the next name at the same
columns. The comparison witnesses start at column 11. -/
def compareColumn (i : Nat) : Swirl.Expr :=
  if 192 ≤ i then k 0
  else if i = 0 then c 10
  else if i = 47 then k 0
  else if 29 ≤ i && i < 37 then .next (2 + (i - 29))
  else if 48 ≤ i && i < 56 then c (2 + (i - 48))
  else if 64 ≤ i then c (11 + (i - 64))
  else if i = 2 || i = 17 then k 2
  else if i = 18 || i = 46 then k 1
  else k 0

/-- Translate the axiom-set comparator into AIR 12. Its initial gate
`cur 0 - cur 47` becomes the single AIR 12 column `cur 10`. -/
def rebase : Swirl.Expr → Swirl.Expr
  | .cur i => compareColumn i
  | .add a b =>
    if a = c 0 ∧ b = .mul (c 47) (k (-1)) then c 10
    else .add (rebase a) (rebase b)
  | .sub a b => .sub (rebase a) (rebase b)
  | .mul a b => .mul (rebase a) (rebase b)
  | .neg a => .neg (rebase a)
  | e => e

def comparePolynomials : List Swirl.Expr :=
  (((List.range 8).flatMap compareZeros) ++ [searching 8]).map rebase

def compareLookups : List Interaction :=
  ((List.range 8).flatMap compareRequests).map fun i =>
    { i with message := i.message.map rebase, count := rebase i.count }

def nextGate : Swirl.Expr := .mul .transition (.sub (c 10) (.next 0))

def checkNames (a : Air) : Bool :=
  a.interactions.contains takeName &&
  Compression.countBit a.zeros (c 0) &&
  a.zeros.contains nextGate &&
  a.zeros.contains (.mul .last (c 10)) &&
  a.zeros.contains (Stores.off 10) &&
  comparePolynomials.all a.zeros.contains &&
  compareLookups.all a.interactions.contains

def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs[11]?).any checkSlot &&
  (key.circuit.airs[12]?).any checkNames &&
  key.circuit.airs.all fun a => a.interactions.all fun i =>
    i.bus != 152 || (a.id == 11 && i == provideName) || (a.id == 12 && i == takeName)

set_option maxHeartbeats 0 in
#guard (Generated.decodeCheckedKernel Generated.candidateSlots).any fun key =>
  Stores.checkInventory key && checkInventory key

end VLean.K.Slot.PublicNames
