import Proof.K.Family.Parent.Address

/-! The rows that admit an inductive type or a constructor of a family.

A constructor of a staged block is admitted by AIR 212, at the member whose
context it requests on bus 70. A constructor of a directly admitted family is
admitted by AIR 214, at a stage of the family that AIR 213 provides on bus 52.
In both cases the message of the bus contains the slot of the type, the last
rank and the root of the block. A constructor of a nested block is admitted by
AIR 242, which reads the root of the block from its own publication chain. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions
open LevelNorm (Member need)
open Judgment.Normal (Active checkBus)
open Nested.Header (contains)
open Nested.Publication (digest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {params : Array F} {events : List Event} {r : Frame}

/-! ## The address blocks -/

def stagedFormer : Block := ⟨212, 0, 29, 30, 372, 0, c 89, k 0, 606, 425, 608, 616, false⟩
def stagedCtor : Block := ⟨212, 1, 166, 167, 424, 1, c 148, c 163, 621, 431, 623, 631, false⟩

/-- The two rules of AIR 213 that provide the stages of a direct family with
constructors. The second rule places its later columns `late` further. -/
def directFormer (gate late : Nat) : Block :=
  ⟨213, gate, 8, 9, 97, 0, k 0, k 0, 292 + late, 238 + late, 294 + late, 302 + late, true⟩

def plainCtor : Block := ⟨214, 0, 13, 72, 21, 1, k 0, k (-1) +ₑ c 170, 361, 267, 363, 371, false⟩
def recursiveCtor : Block := ⟨214, 1, 13, 72, 21, 1, k 0, k (-1) +ₑ c 178, 473, 379, 475, 483, false⟩
def laterCtor : Block := ⟨214, 2, 13, 73, 22, 1, k 0, k (-1) +ₑ c 184, 447, 353, 449, 457, false⟩

def nestedFormer : Block := ⟨242, 52, 74, 75, 236, 0, c 121, k 0, 482, 241, 359, 484, false⟩
def nestedCtor : Block := ⟨242, 54, 74, 75, 258, 1, c 128, c 134, 389, 263, 391, 399, false⟩

/-! ## The links -/

/-- The rows of a block together with further requests. -/
def Block.with (b : Block) (reads : List Interaction) : Member :=
  { b.rule with reads := b.reads ++ reads }

/-- The type of a staged block provides its context on bus 70. -/
def stagedParent : Member :=
  { stagedFormer.with [need 0 127 [c 29, c 433]] with
    bus := 70, message := Seal.familyContext.map c, mult := 779 }

def stagedChild : Member :=
  stagedCtor.with [need 1 127 [c 38, c 429], need 1 127 [c 166, c 429], need 1 70 (Seal.ctorContext.map c)]

/-- The type of a direct family provides its stages on bus 52. -/
def directParent (gate late mult eliminator : Nat) (prop : F) : Member :=
  { (directFormer gate late).with [need gate 127 [c 8, k 0]] with
    bus := 52, mult := mult
    message := [c 8, c 48, c 32, c 42, c 72, c eliminator, k prop, c 97, c 39] ++ digest (238 + late) }

def directParents : List Member := [directParent 1 0 459 121 0, directParent 2 3 475 123 1]

def directChild (b : Block) : Member :=
  b.with [need b.gate 127 [c 13, k 0],
    need b.gate 52 ([c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root)]

def directCtors : List Block := [plainCtor, recursiveCtor, laterCtor]

/-- The rows without a bus of their own: the AIR of each has its content. -/
def rows : List Member :=
  stagedChild :: directCtors.map directChild ++ [nestedFormer.rule, nestedCtor.rule]

def checkInventory (key : OracleCircuit) : Bool :=
  checkInterface key && checkBus key 70 [stagedParent] && checkBus key 52 directParents &&
    rows.all fun m => (key.circuit.airs[m.air]?).any (contains m)

/-- The rows of a block with further requests are rows of the block. -/
theorem active_block {b : Block} {m : Member} (h : Active params events m r) (gate : m.selector = b.gate)
    (zeros : m.zeros = b.zeros) (reads : ∀ it ∈ b.reads, it ∈ m.reads) : Active params events b.rule r :=
  ⟨by rw [← h.live, gate]; rfl, fun mem => h.zero (zeros ▸ mem), fun mem => h.send (reads _ mem),
    fun mem => absurd mem List.not_mem_nil⟩

theorem active_with {b : Block} {extra : List Interaction} (h : Active params events (b.with extra) r) :
    Active params events b.rule r :=
  active_block h rfl rfl fun _ mem => List.mem_append_left _ mem

end VLean.K.Family.Parent
