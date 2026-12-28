import Proof.K.Expressions.Rows

/-! The bus 130 providers and their slot reads in the grouped AIRs. -/

set_option autoImplicit false
namespace VLean.K.Slot.Staged
open Swirl

local notation "c" => Swirl.Expr.cur

structure StageProvider where
  air : Nat
  gate : Nat
  mult : Nat
  block : Swirl.Expr
  slot : Nat
  first : Nat
  last : Nat
  kindCol : Nat
  kind : F

def StageProvider.provider (p : StageProvider) : Interaction :=
  ⟨130, [p.block, c p.slot, c p.first, c p.last], .neg (c p.mult), 0⟩

def StageProvider.slotRead (p : StageProvider) : Interaction :=
  ⟨7, c p.slot :: c p.kindCol :: (List.range' (p.kindCol + 1) 22).map Swirl.Expr.cur,
    c p.gate, 1⟩

def StageProvider.inactive (p : StageProvider) : Swirl.Expr :=
  .mul (.sub (.lit 1) (c p.gate)) (c p.mult)

def StageProvider.kindConstraint (p : StageProvider) : Swirl.Expr :=
  .mul (c p.gate) (.sub (c p.kindCol) (.lit p.kind))

private def providers : List StageProvider :=
  [⟨212, 0, 764, c 22, 233, 257, 372, 234, 6⟩,
   ⟨212, 1, 781, c 31, 166, 317, 424, 167, 5⟩,
   ⟨213, 0, 429, .lit 0, 8, 32, 68, 9, 4⟩,
   ⟨213, 0, 430, .lit 0, 35, 32, 68, 36, 6⟩,
   ⟨213, 1, 444, c 32, 8, 39, 97, 9, 4⟩,
   ⟨213, 1, 445, c 32, 48, 39, 97, 49, 6⟩,
   ⟨213, 2, 460, c 32, 8, 39, 97, 9, 4⟩,
   ⟨213, 2, 461, c 32, 48, 39, 97, 49, 6⟩,
   ⟨214, 0, 549, c 6, 13, 20, 21, 72, 5⟩,
   ⟨214, 1, 558, c 6, 13, 20, 21, 72, 5⟩,
   ⟨214, 2, 567, c 6, 13, 20, 22, 73, 5⟩]

private def StageProvider.matches (p : StageProvider) (a : Air) (it : Interaction) : Bool :=
  a.id == p.air && it == p.provider &&
    a.interactions.contains p.slotRead && a.zeros.contains p.inactive &&
    a.zeros.contains p.kindConstraint

/-- All interactions on bus 130 have either a checked bit count or a checked
provider with a gated lookup of the same slot and a fixed kind. -/
def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 130 || Range.requestCountBit a.zeros it.count ||
    providers.any fun p => p.matches a it

theorem route_of_inventory {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (registered : it ∈ a.interactions) (bus : it.bus = 130) :
    Range.requestCountBit a.zeros it.count = true ∨
      ∃ p : StageProvider, it = p.provider ∧ p.slotRead ∈ a.interactions ∧
        p.inactive ∈ a.zeros ∧ p.kindConstraint ∈ a.zeros ∧ p.kind ∈ [4, 5, 6] := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked a airMem) it registered
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at check
  rcases check with bit | provided
  · exact .inl bit
  · obtain ⟨p, listed, shape⟩ := List.any_eq_true.mp provided
    simp only [StageProvider.matches, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem] at shape
    obtain ⟨⟨⟨⟨_, eq⟩, slot⟩, inactive⟩, kind⟩ := shape
    have kinds : (providers.map StageProvider.kind).all (fun k => [4, 5, 6].contains k) = true := by
      decide
    have known := List.all_eq_true.mp kinds p.kind (List.mem_map_of_mem listed)
    exact .inr ⟨p, eq, slot, inactive, kind, List.contains_iff_mem.mp known⟩

end VLean.K.Slot.Staged
