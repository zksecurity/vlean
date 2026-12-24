import Proof.K.Judgment.CheckLet
import Proof.K.Judgment.Constants.DeclarationRanks
import Proof.K.Judgment.Projection.Ranks
import Proof.K.Slot.Type
import Proof.K.Spine.Rows

/-! The two standalone projection typing AIRs from `Rule::projection_type`
with `Rule::typing`. Their columns and requests coincide, except for the bus
of the conclusion and of the premise on the projected structure. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Column layout, in the order of the exported field names:
`S` 1, `T` 10, `args` 19, slot `c` 26, `ctor_ty` 50, `e` 59, `family` 68,
`fields` 77, `head` 84, `i` 93, `indices` 96, slot `k` 103, `nf` 127,
`params` 130, `rec` 137, `shifted` 140, `type_args` 149, `u` 156, `us` 159,
`x` 165 and the rank 174. The premise ranks follow at 181, 184, 187, 193,
196, 199, 202 and 205. -/
def layout (air bus : Nat) : Rule.Layout where
  air := air
  left := 59
  right := 10
  rank := 174
  reads := [
    Rule.record 84,
    .request 5 (List.range' 77 7) (c 0),
    .request 5 (List.range' 96 7) (c 0),
    .request 5 (List.range' 130 7) (c 0),
    .request 7 (List.range' 26 24) (c 0),
    .request 7 (List.range' 103 24) (c 0),
    .request 6 (List.range' 159 6) (c 0),
    equalWhen 0 60 (k 8), equalWhen 0 61 (c 26), equalWhen 0 62 (c 93), equalWhen 0 63 (c 165),
    equalWhen 0 85 (k 3), equalWhen 0 86 (c 26), equalWhen 0 87 (c 159),
    equalWhen 0 28 (c 156), equalWhen 0 163 (c 156),
    equalWhen 0 100 (k 0), equalWhen 0 81 (c 93), equalWhen 0 199 (c 202),
    .split (c 0) (c 93) 94 95, .split (c 0) (c 127) 128 129,
    .split (c 0) (Rule.gap 127 93) 179 180,
    Rule.smaller 174 181, Rule.smaller 174 184, Rule.smaller 174 187, Rule.smaller 174 196,
    Rule.smaller 174 199, Rule.smaller 174 202, Rule.smaller 174 205] ++
    Rule.optional 1 68 190 192 174 193 ++ [
    .request bus [165, 1, 187] (c 0),
    .request 20 [1, 68, 193] (c 192),
    .request 15 [68, 84, 149] (c 0),
    .request 60 [130, 96, 149] (c 0),
    .request 60 [130, 77, 19] (c 0),
    .request 24 [26, 156, 29, 181] (c 0),
    .request 158 [26, 103, 159, 134, 93, 184] (c 0),
    .request 109 [50, 159, 140] (c 0),
    .request 85 [103, 134, 127, 199] (c 0),
    .request 24 [103, 156, 50, 202] (c 0),
    .request 88 [26, 165, 68, 140, 19, 134, 10, 205] (c 0)]
  inst := [⟨86, [c 103, c 26, k 0], c 0, 1⟩,
    ⟨84, [c 26, c 134, c 100, k 1, c 137, c 196], c 0, 1⟩]

def typingRoute (air bus : Nat) : Route :=
  ⟨air, 59, bus, [c 59, c 10, c 174], 208, .standalone 0⟩

private def typingMatches (key : OracleCircuit) (air bus : Nat) : Bool :=
  (layout air bus).matches key &&
  (key.circuit.airs[air]?).any fun a =>
    decide (a.interactions[59]? = some (typingRoute air bus).provider)

/-- Both typing layouts, the rank certificates of the declaration type and
helper buses, the slot record behind every declaration type provider and
the two providers of the spine bus. -/
def checkInventory (key : OracleCircuit) : Bool :=
  typingMatches key 153 18 && typingMatches key 154 19 &&
  Constants.checkDeclarationRanks key && checkRanks key && Slot.checkTypes key &&
  Spine.checkInventory key

#guard Generated.candidateCircuit.any checkInventory

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event}

theorem layout_matches (inventory : checkInventory key = true) :
    (layout 153 18).matches key = true ∧ (layout 154 19).matches key = true := by
  simp only [checkInventory, typingMatches, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.1.1.1.1.1, inventory.1.1.1.1.2.1⟩

theorem declarationRanks (inventory : checkInventory key = true) :
    Constants.checkDeclarationRanks key = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact inventory.1.1.1.2

theorem ranked (inventory : checkInventory key = true) {bus : Nat} (mem : bus ∈ rankedBuses) :
    checkRanked key bus = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact List.all_eq_true.mp inventory.1.1.2 bus mem

theorem slotTypes (inventory : checkInventory key = true) : Slot.checkTypes key = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact inventory.1.2

theorem spines (inventory : checkInventory key = true) : Spine.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  exact inventory.2

/-- Read the checked requirements of a live provider row of AIR 153 on the
Check bus or of AIR 154 on the Infer bus. -/
theorem of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {air bus : Nat} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x,y,rank])
    (selected : route.air = air) (site : (air = 153 ∧ bus = 18) ∨ (air = 154 ∧ bus = 19)) :
    let r := frameAt trace pv j
    Rule.Active (layout air bus) params events r ∧ cell r.cur 59 = x ∧ cell r.cur 10 = y ∧
      cell r.cur 174 = rank := by
  obtain ⟨check, infer⟩ := layout_matches inventory
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Rule.of_provider (l := layout 153 18) check routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 153) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [typingRoute 153 18] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  · exact Rule.of_provider (l := layout 154 19) infer routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 154) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [typingRoute 154 19] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)

end VLean.K.Judgment.Projection
