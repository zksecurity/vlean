import Proof.K.Family.Relative.Inventory
import Proof.K.Family.Parent.Inventory

/-! The rows that admit a block, and the root that each of them commits to.

Bus 131 holds one message for each admission rank. Six rules admit a rank with a
block root: the three direct families and the ordinary staged seal in AIR 213,
and the certificate of a nested block in AIR 242. The rule for an empty family,
the two rules for a family with constructors and the seal each have a register
of their own. `Nested.Header.checkAdmission` already lists the register of the
nested certificate and bounds the count of every other register of the bus, and
`Family.Seal.checkAdmission` lists the register of the seal. This file adds the
three direct ones. -/

set_option autoImplicit false
namespace VLean.K.Family.Common
open Swirl

local notation "c" => Swirl.Expr.cur

/-- A register of AIR 213 on the admission bus. The rows selected by `gate` admit
the rank in column `rank`. They have the root of the block at `root`. -/
structure Port where
  register : Nat
  gate : Nat
  rank : Nat
  root : Nat
  deriving DecidableEq

def Port.interaction (x : Port) : Interaction := ⟨131, [c x.rank], .neg (c x.gate), 1⟩

/-- The empty family, and the two families with constructors: a positive sort and `Prop`. -/
def empty : Port := ⟨43, 0, 68, 232⟩
def positive : Port := ⟨125, 1, 97, 238⟩
def prop : Port := ⟨208, 2, 97, 241⟩

def directs : List Port := [empty, positive, prop]

/-- The seal of a staged block. Its register has the public flag as a second factor. -/
def sealed : Port := ⟨302, 4, 90, 101⟩

def ports : List Port := sealed :: directs

/-- The direct rules admit their ranks on these registers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  directs.all fun x => (key.circuit.airs[213]?).any fun a =>
    decide (a.interactions[x.register]? = some x.interaction)

/-- One register belongs to one rule. -/
theorem port_eq {x y : Port} (hx : x ∈ ports) (hy : y ∈ ports) (same : x.register = y.register) : x = y := by
  have all : (ports.all fun x => ports.all fun y => x.register != y.register || x == y) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp all x hx) y hy
  simpa only [same, bne_self_eq_false, Bool.false_or, beq_iff_eq] using h

end VLean.K.Family.Common
