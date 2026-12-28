import Proof.K.BlockExport.Inventory

/-! Slot registers of the block-member providers in `ExportCore.routes`.
The kind codes and address roles follow `vlean-circuit/src/store.rs` and
`vlean-hash/src/lib.rs`, respectively. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl ExportCore BlockExport

/-- The second limb of the member address header prescribed by the route.
Direct-admission rows use one of the two setup headers. -/
def groupedRole (route : Route) : F :=
  match addressHeader route.air route.register with
  | some (.row (.lit role) _ _) => role
  | some (.setup true) => 2
  | _ => 0

/-- The candidate's Slot request register and kind column for each provider.
AIR 214 reads the occurrence separately from the other Slot fields. -/
def groupedSlotLayout : Nat → Nat → Option (Nat × Nat)
  | 212, 141 => some (3, 30)
  | 212, 159 => some (35, 234)
  | 212, 320 => some (189, 167)
  | 213, 60 => some (0, 9)
  | 213, 74 => some (3, 36)
  | 213, 142 => some (77, 9)
  | 213, 156 => some (82, 49)
  | 213, 225 => some (160, 9)
  | 213, 239 => some (165, 49)
  | 214, 55 => some (6, 72)
  | 214, 128 => some (64, 72)
  | 214, 202 => some (137, 73)
  | 242, 1905 => some (1852, 185)
  | 242, 1930 => some (1810, 75)
  | 242, 2039 => some (1978, 177)
  | 242, 2148 => some (2044, 75)
  | _, _ => none

def groupedSlotRequest (route : Route) (kindCol : Nat) : Interaction :=
  ⟨7, .cur route.occurrence :: .cur kindCol ::
    (List.range' (kindCol + 1) 22).map .cur, .cur route.gateCol, 1⟩

def groupedKindZero (route : Route) (kindCol : Nat) : Swirl.Expr :=
  .mul (.cur route.gateCol) (.sub (.cur kindCol) (.lit (4 + groupedRole route)))

def checkGroupedSlot (a : Air) (route : Route) : Bool :=
  match groupedSlotLayout route.air route.register with
  | some (reg, kindCol) =>
    decide (a.interactions[reg]? = some (groupedSlotRequest route kindCol)) &&
      a.zeros.contains (groupedKindZero route kindCol)
  | none => false

/-- Check the Slot request and its kind constraint for each grouped provider
in every matching AIR of the key. -/
def checkGroupedSlots (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    if blockMemberAir a.id then
      (routes.filter fun route => route.air == a.id).all (checkGroupedSlot a)
    else true

/-- Complete kind enumeration for the grouped export inventory, keyed by
(AIR, provider register). Kind 4 is a former, 5 a constructor, and 6 a recursor. -/
theorem grouped_route_kinds :
    ((routes.filter fun route => blockMemberAir route.air).map
      (fun route => (route.air, route.register, (4 : F) + groupedRole route))) =
    [(212, 141, 4), (212, 159, 6), (212, 320, 5),
     (213, 60, 4), (213, 74, 6), (213, 142, 4), (213, 156, 6), (213, 225, 4), (213, 239, 6),
     (214, 55, 5), (214, 128, 5), (214, 202, 5),
     (242, 1905, 6), (242, 1930, 4), (242, 2039, 6), (242, 2148, 5)] := by
  decide

end VLean.K.Slot.Kind
