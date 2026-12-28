import Proof.K.Nested.Normal

/-! The exported K circuit carries the thirty-two providers of the nested
normalization buses, and the inventories that `reads_of_checked_batch`
takes as premises hold on it.

Each mutation removes or alters one constraint that the proofs read: a
request, a tag, an equation, a range lookup or a provider. The inventory of
the bus must reject the altered circuit, and a mutation that leaves its AIR
unchanged is an error. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl
open LevelNorm (Member on need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def changeAir (key : OracleCircuit) (air : Nat) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a =>
      if i = air then (edit a) else a } }

private def rejectMutation (key : OracleCircuit) (check : OracleCircuit → Bool)
    (label : String) (edit : Air → Air) (air : Nat := 243) : IO Unit := do
  let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit a
  if altered.zeros == a.zeros && altered.interactions == a.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  if check (changeAir key air edit) then
    throw (IO.userError s!"Normalization inventory accepted mutation ({label})")

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase i }

private def dropZero (z : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.erase z }

private def changeRead (i j : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun x => if x == i then j else x }

private def addProvider (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions ++ [i] }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Normalization layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Normalization bus routing mismatch")
  unless checkExternal key do
    throw (IO.userError "Normalization helper inventory mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key &&
      Arrays.checkInventory key do
    throw (IO.userError "Normalization store layout mismatch")
  -- NpHR
  rejectMutation key checkHR "missing beta instantiation request" <|
    dropRead (need 7 165 [c 65, c 56, k 0, c 83])
  rejectMutation key checkHR "missing lambda tag of the applied head" <|
    dropZero (on 7 (c 96 -ₑ k 5))
  rejectMutation key checkHR "zeta instantiation at depth one" <|
    changeRead (need 8 165 [c 56, c 95, k 0, c 74]) (need 8 165 [c 56, c 95, k 1, c 74])
  rejectMutation key checkHR "missing height range of the applied function" <|
    dropRead (need 9 0 [c 107])
  rejectMutation key checkHR "missing second step of a transitive reduction" <|
    dropRead (need 10 255 [c 80, c 83, c 65])
  rejectMutation key checkHR (air := 249) "unlisted NpHR provider" <|
    addProvider { hrRefl.provider with count := .neg (c 74) }
  -- NpInert
  rejectMutation key checkInert "missing stage read of the family head" <|
    dropRead (need 14 246 [c 63, c 103, c 163, c 70, k 1])
  rejectMutation key checkInert "stuck constant read with the family bit" <|
    changeRead (need 15 246 [c 63, c 103, c 163, c 70, k 0])
      (need 15 246 [c 63, c 103, c 163, c 70, k 1])
  rejectMutation key checkInert "missing universe range guard" <|
    dropRead (need 11 190 [c 63, c 133, c 81 +ₑ c 108])
  rejectMutation key checkInert "missing header read" <|
    dropRead (header 12 56 72 75)
  rejectMutation key checkInert "missing lower bound of the range guard" <|
    dropZero (on 13 ((k 1 +ₑ c 127 *ₑ k (-1)) *ₑ c 97 -ₑ c 149))
  rejectMutation key checkInert "missing spine of the free-variable head" <|
    dropRead (need 13 15 [c 70, c 82, c 56])
  rejectMutation key checkInert (air := 253) "missing Pi tag" <|
    dropZero (on 15 (c 30 -ₑ k 6))
  -- NpHN
  rejectMutation key checkHN (air := 252) "missing head reduction request" <|
    dropRead (need 11 255 [c 39, c 24, c 42])
  rejectMutation key checkHN (air := 252) "missing inert request" <|
    dropRead (need 11 256 [c 17, c 33, c 54, c 51, c 42])
  -- NpRigid
  rejectMutation key checkRigid "missing closedness request" <|
    dropRead (need 16 194 [c 63, k 0])
  rejectMutation key checkRigid "missing free-variable tag" <|
    dropZero (on 17 (c 83 -ₑ k 1))
  rejectMutation key checkRigid "rigid head read without the family bit" <|
    changeRead (need 18 246 [c 63, c 103, c 163, c 70, k 1])
      (need 18 246 [c 63, c 103, c 163, c 70, k 0])
  -- NpDef
  rejectMutation key checkDef "missing rigid request at the stop" <|
    dropRead (need 19 258 [c 59, c 75, c 56 +ₑ c 93 *ₑ k (-1), c 93, c 84])
  rejectMutation key checkDef "missing bundle range at the stop" <|
    dropRead ⟨0, [c 98], c 19 *ₑ c 96, 1⟩
  rejectMutation key checkDef "missing definition view read" <|
    dropRead (need 20 243 [c 69, c 109, c 130, c 76, c 63, c 166, c 190])
  rejectMutation key checkDef "missing level instantiation of the body" <|
    dropRead (need 20 174 [c 190, c 184, c 175])
  rejectMutation key checkDef "missing head of the reduced term" <|
    dropRead (need 20 61 [c 121, c 56, c 133])
  rejectMutation key checkDef "missing number of level arguments" <|
    dropZero (on 20 (c 188 -ₑ c 63))
  rejectMutation key checkDef "missing view level range" <|
    dropRead (need 20 0 [c 213])
  rejectMutation key checkDef "missing height range of the unfolding" <|
    dropRead (need 20 0 [c 209])
  rejectMutation key checkDef "unfolding at an unchanged step count" <|
    changeRead (need 20 259 [c 69, c 109, c 66, c 115, k (-1) +ₑ c 142, c 145, c 154])
      (need 20 259 [c 69, c 109, c 66, c 115, c 142, c 145, c 154])
  -- NpNorm
  rejectMutation key checkNorm "missing code of the universe names" <|
    dropZero (on 21 (c 93 -ₑ c 97))
  rejectMutation key checkNorm "missing definition path request" <|
    dropRead (need 22 259 [c 59, c 75, c 56, c 81, c 84, c 66, c 87])
  rejectMutation key checkNorm "missing step limit range" <|
    dropRead (need 22 0 [c 98])
  rejectMutation key checkNorm "ungated provider multiplicity" <|
    dropZero normDef.off
  -- NpNonProof
  rejectMutation key checkNonProof "missing view read" <|
    dropRead (need 27 240 [c 62, c 105, c 108, c 69, c 56, c 117])
  rejectMutation key checkNonProof "missing sort telescope request" <|
    dropRead (need 27 262 [c 117, c 102])
  rejectMutation key checkNonProof "missing view level range" <|
    dropRead (need 27 0 [c 140])
  rejectMutation key checkNonProof "missing result of the constant head" <|
    dropZero (on 27 (c 114 -ₑ c 144))
  rejectMutation key checkNonProof "missing function head request" <|
    dropRead (need 28 261 [c 68, c 93, c 65, c 84, c 96])
  rejectMutation key checkNonProof "missing bound variable tag" <|
    dropZero (on 31 (c 67))
  rejectMutation key checkNonProof "sort leaf answering zero" <|
    addProvider ⟨261, [c 59, c 75, c 56, c 66, k 0], .neg (c 357), 0⟩
  -- NpEndsSort
  rejectMutation key checkEndsSort "missing sort tag" <|
    dropZero (on 33 (c 57 -ₑ k 2))
  rejectMutation key checkEndsSort "missing body request" <|
    dropRead (need 34 262 [c 56, c 74])
  rejectMutation key checkEndsSort "missing sort exclusion" <|
    dropZero (on 35 (c 65))
  IO.println "Matched 32 nested normalization providers and their helper inventories"
  IO.println "Rejected forty-one provider mutations"

end VLean.K.Nested.Normal
