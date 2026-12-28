import Proof.K.Structural
import Proof.K.CandidateSlots

/-! The two providers of `Bus::Spine` (15) in
`crates/vlean-circuit/src/rule.rs`, `Rule::structural`. The bus inventory
checks registers in every AIR, including grouped consumers. Both providers
are standalone in the production key. -/

set_option autoImplicit false
namespace VLean.K.Spine
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The non-application row provides `[e, e, args]` with an empty array. -/
def head : Structural.Rule :=
  ⟨123, 19, [8, 8, 1],
    zeroTest (c 0) (k (-4) +ₑ c 9) 17 18 ++
    [equalWhen 0 17 (k 0), equalWhen 0 2 (k 0),
     .request 3 (List.range' 8 9) (c 0),
     .request 5 (List.range' 1 7) (c 0)]⟩

/-- The application row requests `[f, h, prefix]` and provides
`[e, h, result]` after appending the argument to the prefix. -/
def app : Structural.Rule :=
  ⟨122, 51, [24, 42, 17],
    [equalWhen 0 25 (k 4), equalWhen 0 26 (c 33), equalWhen 0 27 (c 1),
     equalWhen 0 18 (k 1), equalWhen 0 19 (c 10), equalWhen 0 20 (c 1),
     .request 3 (List.range' 24 9) (c 0),
     .request 5 (List.range' 17 7) (c 0),
     .request 15 [33, 42, 10] (c 0)]⟩

def checkInventory (key : OracleCircuit) : Bool :=
  Structural.checkBus key 15 [head, app]

#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Spine
