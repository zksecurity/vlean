import Proof.K.LevelNorm.Descent

/-! # Level normalization requests

A unit request `[u, n]` on bus 142 of an evaluated batch states
`Core.LNorm (Levels.read traces u) (Levels.read traces n)`.

The only providers of buses 142 (LNorm), 143 (LArg), 144 (LNList) and 145
(LDom) are eight members of the grouped AIR 229, checked on the candidate
circuit in `LevelNorm/Inventory.lean`. `LevelNorm/Routing.lean` matches a unit
request with a row where one of those members is selected.
`LevelNorm/Rows.lean` applies the Lean rule of each member, and
`LevelNorm/Descent.lean` closes the four mutually dependent buses by
induction on the requested level. Nothing is assumed about those four buses.

The level and level array records are read from the checked stores. The facts
of the other buses that the rows request are explicit premises, one per bus. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every unit request on the LNorm bus is a level normalization. -/
theorem levelNorms (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (inventory : checkInventory key = true)
    (offsets : Offsets traces events) (maxes : Maxes traces events)
    (imaxes : IMaxes traces events) (orders : Orders traces events)
    (flats : Flats traces events) (dominations : Dominations traces events) :
    ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events →
      Core.LNorm (Levels.read traces u) (Levels.read traces n) := by
  intro u n sent
  exact (descent ⟨batch, levels, arrays, inventory, offsets, maxes, imaxes, orders, flats,
    dominations⟩ _).norm sent (Nat.lt_succ_self _)

#print axioms levelNorms

end VLean.K.LevelNorm
