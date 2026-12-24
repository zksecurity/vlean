import Proof.K.BlockExport.Inventory
import Proof.K.Slot.Sources

/-! Interface registers of the grouped block-member providers. A member's
INFO starts with a header holding its tag and universe arity, followed by
the name and the type. Fourteen of the sixteen providers compute these
three blocks on their own row. The two direct recursors read them from
the constructor chain. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The header register is followed by the name and type registers. The
type digest is requested for the type index at `hash`. -/
structure Plan where
  tag : F
  header : Nat
  arity : Nat
  fields : List Swirl.Expr
  state : Nat
  name : Nat
  typeIndex : Nat
  typeDigest : Nat
  hash : Nat

/-- Keyed by the AIR and the provider register, as in `ExportCore.routes`. -/
def plan : Nat → Nat → Option Plan
  | 212, 141 => some ⟨68, 120, 31, [c 223, c 114, c 66, c 434, k 0, k 0], 563, 37, 32, 555, 119⟩
  | 212, 159 => some ⟨70, 112, 235, [c 223, c 114, c 26, c 163, c 86, c 66], 528, 241, 236, 520, 111⟩
  | 212, 320 => some ⟨69, 301, 168, [c 283, c 117, k 0, k 0, k 0, k 0], 579, 174, 169, 571, 300⟩
  | 213, 60 => some ⟨68, 40, 10, [k 0, k 0, k 0, k 0, k 0, k 0], 240, 16, 11, 167, 30⟩
  | 213, 74 => some ⟨70, 34, 37, [k 0, k 0, k 1, k 0, k 0, k 0], 199, 43, 38, 191, 33⟩
  | 213, 142 => some ⟨68, 122, 10, [k 0, k 0, c 36, c 204, k 0, k 0], 246, 16, 11, 221, 118⟩
  | 213, 225 => some ⟨68, 205, 10, [k 0, k 0, c 36, c 206, k 0, k 0], 249, 16, 11, 224, 201⟩
  | 214, 55 => some ⟨69, 37, 73, [k 0, k 0, k 0, k 0, k 0, k 0], 317, 79, 74, 309, 34⟩
  | 214, 128 => some ⟨69, 110, 73, [k 0, k 1, k 0, k 0, k 0, k 0], 429, 79, 74, 421, 107⟩
  | 214, 202 => some ⟨69, 184, 74, [k 0, k 1, k 0, k 0, k 0, k 0], 403, 80, 75, 395, 181⟩
  | 242, 1905 => some ⟨70, 1881, 186, [c 142, c 178, c 136, c 139, k 0, c 181], 289, 192, 187, 281, 1880⟩
  | 242, 1930 => some ⟨68, 1911, 157, [c 142, c 178, c 181, c 223, k 0, k 0], 440, 82, 77, 432, 1910⟩
  | 242, 2039 => some ⟨70, 2009, 178, [c 131, c 167, c 125, c 128, k 0, c 170], 271, 184, 179, 263, 2008⟩
  | 242, 2148 => some ⟨69, 2129, 173, [c 158, c 152, k 0, k 0, k 0, k 0], 347, 82, 77, 338, 2127⟩
  | _, _ => none

def headerStep (gate : Nat) (tag : F) (arity : Nat) (fields : List Swirl.Expr) (state : Nat) :
    Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ (k tag :: c arity :: fields) ++ (Limbs.row state).exprs, c gate, 1⟩

/-- One compression of a grouped AIR. The state at `left` absorbs the
block at `right` into the state at `out`. -/
def compressStep (gate left right out : Nat) : Interaction :=
  ⟨2, (Limbs.row left).exprs ++ (Limbs.row right).exprs ++
    (List.range 8).map (fun i => .add (.mul (c (left + i)) (k (-1))) (c (out + i))), c gate, 1⟩

def hashRequest (gate index digest : Nat) : Interaction :=
  ⟨29, c index :: (Limbs.row digest).exprs, c gate, 1⟩

def agrees (a : Air) (gate left right : Swirl.Expr) : Bool :=
  left == right || a.zeros.contains (.mul gate (.sub left right)) ||
    a.zeros.contains (.mul gate (.sub right left))

/-- A Slot request of the row holds the arity and the type index that the
interface uses. The header of AIR 242 reads a copy of the arity. -/
def bindsSlot (a : Air) (gate occurrence arity typeIndex : Nat) (slot : Interaction) : Bool :=
  match slot.message with
  | id :: _ :: slotArity :: type :: _ =>
    slot.bus == 7 && slot.count == c gate && id == c occurrence &&
      type == c typeIndex && agrees a slot.count slotArity (c arity)
  | _ => false

/-- The header, name and type compressions under one selector, and the
request that names the type digest. -/
def Plan.head (p : Plan) (a : Air) (gate : Nat) : Bool :=
  p.fields.length == 6 &&
  decide (a.interactions[p.header]? = some (headerStep gate p.tag p.arity p.fields p.state)) &&
  decide (a.interactions[p.header + 1]? = some (compressStep gate p.state p.name (p.state + 8))) &&
  decide (a.interactions[p.header + 2]? =
    some (compressStep gate (p.state + 8) p.typeDigest (p.state + 16))) &&
  decide (a.interactions[p.hash]? = some (hashRequest gate p.typeIndex p.typeDigest))

def Plan.check (p : Plan) (a : Air) (route : Route) : Bool :=
  p.head a route.gateCol &&
  a.interactions.any (fun slot => Slot.tiesSlot a route slot &&
    bindsSlot a route.gateCol route.occurrence p.arity p.typeIndex slot)

/-- Check the interface registers of every planned provider in the key. -/
def checkInterfaces (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (routes.filter fun route => route.air == a.id).all fun route =>
      match plan route.air route.register with
      | some p => p.check a route
      | none => true

/-- The INFO limbs of the route are the state after the type. -/
def Plan.closes (p : Plan) (route : Route) : Bool :=
  match route.computation with
  | .chain _ _ (.row info) _ _ => info == p.state + 16
  | .chain _ _ (.params _) _ _ => false
  | .quotient _ => false

/-- Eleven providers finish their interface with the type. -/
def closedRoutes : List (Nat × Nat) :=
  [(212, 141), (212, 320), (213, 60), (213, 74), (213, 142), (213, 225),
    (214, 55), (214, 128), (214, 202), (242, 1930), (242, 2148)]

/-- A recursor with rules continues the chain. Two of them start it on
another row. -/
def chainedRoutes : List (Nat × Nat) :=
  [(212, 159), (213, 156), (213, 239), (242, 1905), (242, 2039)]

/- Every grouped provider is in exactly one of the two lists, and the
closed ones are those whose plan ends at the INFO limbs. -/
example : (routes.filter fun route => BlockExport.blockMemberAir route.air).all (fun route =>
    closedRoutes.contains (route.air, route.register) !=
      chainedRoutes.contains (route.air, route.register)) = true := by decide

example : routes.all (fun route =>
    (closedRoutes.contains (route.air, route.register) ==
      (plan route.air route.register).any (·.closes route))) = true := by decide

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInterfaces

end VLean.K.GroupedExport
