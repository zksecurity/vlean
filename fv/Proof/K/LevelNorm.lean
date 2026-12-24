import Proof.K.LevelNorm.Descent

/-! # Level normalization requests

A unit request `[u, n]` on bus 142 of an evaluated batch states
`Core.LNorm (Levels.read traces u) (Levels.read traces n)`.

`LevelNorm/Inventory.lean` checks on the candidate circuit that the only
providers of buses 140 (LLt), 141 (LFlat), 142 (LNorm), 143 (LArg), 144
(LNList), 145 (LDom) and 146 (LDomN) are the twenty members of the grouped
AIR 229, and that the only providers of bus 112 (LOffset) are AIRs 105 and
106. `LevelNorm/Routing.lean` matches a unit request on one of these buses
with a row where one of those rules is selected.

`LevelNorm/Offset.lean`, `Flat.lean`, `Order.lean` and `Domination.lean`
prove the unit facts of LOffset, LFlat, LLt and LDomN, each by induction on
the size of the requested level. `LevelNorm/Rows.lean` applies the Lean rule
of each member of LNorm, LArg, LNList and LDom, and `LevelNorm/Descent.lean`
closes these four mutually dependent buses by induction on the requested
level. Nothing is assumed about any of the eight buses.

Level and level array records are read from the checked stores, and array
lookups from the checked LGet bus. The unit facts of bus 113 (LMaxS) and bus
114 (LIMaxS), whose providers are in AIR 228, are the two premises. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every unit request on the LNorm bus is a level normalization. -/
theorem levelNorms (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (inventory : checkInventory key = true)
    (maxes : Maxes traces events) (imaxes : IMaxes traces events) :
    ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events →
      Core.LNorm (Levels.read traces u) (Levels.read traces n) := by
  intro u n sent
  exact (descent ⟨⟨batch, levels, arrays, get, inventory⟩, maxes, imaxes⟩ _).norm sent
    (Nat.lt_succ_self _)

#print axioms levelNorms

end VLean.K.LevelNorm
