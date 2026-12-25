import Proof.K.Slot.FamilyIds
import Proof.K.RecItem.Local

/-! The rows that carry a recursor rule into the interface of its recursor.

`provide_interface_rule` in the rule AIRs gives the fields of a rule once on bus
134: the rank of the block, the recursor, the position of the rule, the
constructor, the field count and the index of the right side. The rows of AIR
72 (`rec_rule` in `crates/vlean-circuit/src/interface.rs`) are its only readers.

AIR 72 does not absorb the digest that bus 82 carries. It computes a digest
relative to the block. A constructor of the block enters it by its coordinates
under tag 60, and the right side enters it by its relative digest on bus 136. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl
open LevelNorm (Member on need)
open Nested.Header (splitAt)
open Nested.Publication (digest headerCall)
open Slot.FamilyIds (Port Place places absorb checkPorts take ruleTake ruleGive same)
open RecItem (LocalPlan localPlans)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The reader of the fields -/

/-- The fields `rank, recursor, position, constructor, field count, right side`. -/
def fieldsTake : List Swirl.Expr := [c 1, c 2, c 3, c 4, c 5, c 6]

/-- The coordinates 35 to 37 of a constructor of the block at the rank. -/
def coordinatesTake : List Swirl.Expr := [c 1, c 4, c 35, c 36, c 37]

/-- The reference to the constructor. The digest at 54 is the difference
between the local reference at 38 and the address at 46, or zero. -/
def reference : List Swirl.Expr := (List.range 8).map fun i => c (46 + i) +ₑ c (54 + i)

/-- AIR 72. Column 34 holds one if the record of the constructor has the rank
of the block. The digest of the rule is at 86. -/
def reader : Member :=
  Slot.FamilyIds.rule 72 0
    (same 1 15 32 ++ [c 0 *ₑ c 32 -ₑ c 34] ++
      (List.range 8).map fun i => c 34 *ₑ (c (38 + i) +ₑ c (46 + i) *ₑ k (-1)) -ₑ c (54 + i))
    [need 0 134 fieldsTake, need 0 7 (c 4 :: (List.range' 9 23).map c), ⟨132, coordinatesTake, c 34, 1⟩,
      ⟨2, List.replicate 8 (k 0) ++ [k 60, c 35, c 36, c 37, k 0, k 0, k 0, k 0] ++ digest 38, c 34, 1⟩,
      ⟨28, c 4 :: digest 46, c 0 +ₑ c 34 *ₑ k (-1), 1⟩, need 0 136 ([c 1, c 6] ++ digest 62),
      headerCall 0 [k 71, c 5, k 0, k 0, k 0, k 0, k 0, k 0] 70,
      need 0 2 (digest 70 ++ reference ++ (List.range 8).map fun i => c (78 + i) +ₑ c (70 + i) *ₑ k (-1)),
      absorb 0 78 62 86, need 0 135 ruleTake, absorb 0 94 86 102, Slot.FamilyIds.give 135 ruleGive]
    [splitAt 0 (c 3) 7]

/-! ## The rows that give the fields -/

/-- A row that gives the fields of a rule. `sent` holds the public flag, and
`hidden` is the private flag of the constructor in a staged block. The record of
the constructor has its rank in the column `own`. -/
structure Giver where
  plan : LocalPlan
  rank : Nat
  sent : Nat
  hidden : Option Nat
  own : Option Nat

/-- The givers belong to the local plans of the rule digest, in the same order.
The constructor of an auxiliary recursor's rule belongs to an earlier block, so
the last row does not compare its rank. -/
def givers : List Giver :=
  localPlans.zipWith (fun plan (rank, sent, flag, own) => ⟨plan, rank, sent, flag, own⟩)
    [(424, 522, some 429, some 173), (21, 275, none, some 78), (21, 387, none, some 78),
      (22, 361, none, some 79), (258, 281, none, some 81), (237, 260, none, none)]

def Giver.message (g : Giver) : List Swirl.Expr :=
  [c g.rank, c g.plan.recursor, g.plan.index, c g.plan.ctor, g.plan.count, c g.plan.rhs]

def Giver.sentIs (g : Giver) : Swirl.Expr :=
  match g.hidden with
  | some h => (k 1 +ₑ c h *ₑ k (-1)) -ₑ c g.sent
  | none => k 1 -ₑ c g.sent

/-- The record of the constructor. Its rank is the sixth field after the kind. -/
def Giver.record (g : Giver) (own : Nat) : Interaction :=
  need g.plan.gate 7 (c g.plan.ctor :: (List.range' (own - 6) 23).map c)

def Giver.rule (g : Giver) : Member :=
  Slot.FamilyIds.rule g.plan.air g.plan.gate
    (on g.plan.gate g.sentIs :: g.own.toList.map fun own => on g.plan.gate (c own -ₑ c g.rank))
    (⟨134, g.message, .neg (c g.plan.gate *ₑ c g.sent), 1⟩ :: g.own.toList.map g.record) []

/-- `interface-rule` -/
def ports : List Port :=
  take reader fieldsTake :: givers.map fun g => ⟨g.rule, .once, g.message, c g.plan.gate *ₑ c g.sent⟩

/-! ## The addresses of the published members -/

/-- The row reads the record of the slot that it publishes, with the address
that it computes. -/
def tiesPlace (a : Air) (p : Place) : Bool :=
  a.interactions.any fun it =>
    match it.message with
    | [] => false
    | id :: fields => it.bus == 7 && id == c p.slot && it.count == c p.gate &&
        Address.tied a it.count (digest p.address) (fields.drop 15)

def checkPlaces (key : OracleCircuit) : Bool :=
  places.all fun p => (key.circuit.airs[p.air]?).any fun a => tiesPlace a p

def checkInventory (key : OracleCircuit) : Bool :=
  checkPorts key 134 ports && checkPlaces key

end VLean.K.Family.RuleFields
