import Proof.K.Family.Common.Inventory
import Proof.K.Nested.Publication.Inventory

/-! The providers of a declared slot (bus 26) and of a provisional type
(bus 130), with the rank in each message.

A point or a quotient requests its singleton AdmissionSpan at this rank. A
direct family of AIR 213 admits the rank on its own row, a constructor of
AIR 214 reads the family on bus 52, and a member of a nested block reads the
header of the block on bus 222. The rows of AIR 212 are those of
`Family/Seal/Inventory.lean`. On bus 130 AIR 212 provides only recursors and
constructors, from `ready` onwards. AIRs 213 and 214 provide the slots of
direct families there. AIR 242 does not provide this bus. -/

set_option autoImplicit false
namespace VLean.K.History.Stage.SealTypes
open Swirl
open LevelNorm (Member need)
open Judgment.Normal (checkBus)
open Family (Seal.member Seal.ctor)
open Family.Common (Port empty positive prop)
open Family.Parent (directChild plainCtor recursiveCtor laterCtor)
open Nested.Publication (publishType publishAux publishCtor)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A row with a singleton span: the four point AIRs and the quotient AIR. -/
structure Single where
  air : Nat
  gate : Nat
  slot : Nat
  rank : Nat
  mult : Nat
  grouped : Bool

def singles : List Single :=
  [⟨201, 0, 21, 73, 180, false⟩, ⟨202, 0, 30, 91, 238, false⟩, ⟨203, 0, 30, 91, 214, false⟩,
    ⟨204, 0, 30, 91, 238, false⟩, ⟨211, 0, 19, 67, 288, true⟩, ⟨211, 1, 19, 67, 292, true⟩,
    ⟨211, 2, 19, 91, 296, true⟩, ⟨211, 3, 19, 67, 300, true⟩]

def Single.rule (s : Single) : Member where
  air := s.air
  selector := s.gate
  bus := 26
  message := [c s.slot, c s.rank]
  mult := s.mult
  grouped := s.grouped
  zeros := []
  reads := [need s.gate 59 [k 0, k 0, c s.rank, c s.rank]]
  splits := []

/-- A provider with the contents of a row that is listed elsewhere. -/
def via (m : Member) (bus mult : Nat) (message : List Swirl.Expr) : Member :=
  { m with bus, mult, message }

/-- A row of a direct family, selected by the gate of its admission register. -/
def direct (x : Port) (bus mult : Nat) (message : List Swirl.Expr) : Member where
  air := 213
  selector := x.gate
  bus := bus
  message := message ++ [c x.rank]
  mult := mult
  zeros := []
  reads := []
  splits := []

/-! ## Declared slots -/

def staged : List Member :=
  [via Seal.member 26 772 [c 29, c 372], via Seal.member 26 777 [c 233, c 372],
    via Seal.ctor 26 789 [c 166, c 424]]

def families : List (Port × Nat × Nat) :=
  [(empty, 437, 8), (empty, 442, 35), (positive, 452, 8), (positive, 457, 48), (prop, 468, 8), (prop, 473, 48)]

def children (bus : Nat) (message : List Swirl.Expr) : List (Family.Parent.Block × Nat) → List Member :=
  List.map fun (b, mult) => via (directChild b) bus mult (message ++ [c b.rank])

def nested : List Member :=
  [via publishType 26 605 [c 184, c 236], via publishType 26 611 [c 74, c 236],
    via publishAux 26 617 [c 176, c 234], via publishCtor 26 624 [c 74, c 258]]

def declared : List Member :=
  singles.map Single.rule ++ staged ++ families.map (fun (x, mult, slot) => direct x 26 mult [c slot]) ++
    children 26 [c 13] [(plainCtor, 554), (recursiveCtor, 563), (laterCtor, 572)] ++ nested

/-! ## Provisional types -/

def stagedStage : List Member :=
  [via Seal.member 130 764 [c 22, c 233, c 257, c 372], via Seal.ctor 130 781 [c 31, c 166, c 317, c 424]]

def familyStage : List (Port × Nat × List Swirl.Expr) :=
  [(empty, 429, [k 0, c 8, c 32]), (empty, 430, [k 0, c 35, c 32]), (positive, 444, [c 32, c 8, c 39]),
    (positive, 445, [c 32, c 48, c 39]), (prop, 460, [c 32, c 8, c 39]), (prop, 461, [c 32, c 48, c 39])]

def provisional : List Member :=
  stagedStage ++ familyStage.map (fun (x, mult, message) => direct x 130 mult message) ++
    children 130 [c 6, c 13, c 20] [(plainCtor, 549), (recursiveCtor, 558), (laterCtor, 567)]

/-- Both buses have exactly these providers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 26 declared && checkBus key 130 provisional

end VLean.K.History.Stage.SealTypes
