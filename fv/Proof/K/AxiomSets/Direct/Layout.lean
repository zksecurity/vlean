import Proof.K.AxiomSets.Layout
import Proof.K.Family.Constructors.Inventory
import Proof.K.Family.Empty.Inventory

/-! The AXSET sites of the direct family rules. `publish_inductive_member` in
`crates/vlean-circuit/src/rule/inductive.rs` reads the set of each member's
slot, reads the reserved empty set 0 and equates the two digests. `ctor_field`
pins the set of a field type to the setup's empty digest.

The inventories of the family rules leave these reads out. The members below
are the same rows with the reads and equations added, so a provider found with
them is also a provider of the original inventory. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.DirectSupport
open Swirl
open LevelNorm (Member need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A set read by member `sel`: its identifier, then its length, open flag
and digest from column `start`. -/
def setAt (sel : Nat) (id : Swirl.Expr) (start : Nat) : Interaction :=
  need sel 34 (id :: c start :: c (start + 1) :: words (start + 2))

/-- One published member: the column of its slot's AXSET field, and the first
columns of the two records whose digests are equated. -/
structure Site where
  ax : Nat
  own : Nat
  empty : Nat

def Site.reads (sel : Nat) (s : Site) : List Interaction :=
  [setAt sel (c s.ax) s.own, setAt sel (k 0) s.empty]

def Site.zeros (sel : Nat) (s : Site) : List Swirl.Expr :=
  equalWords (c sel) (s.own + 2) fun i => c (s.empty + 2 + i)

/-- A row together with the sets of the members that it publishes. -/
def publishing (m : Member) (sites : List Site) : Member :=
  { m with
    zeros := m.zeros ++ sites.flatMap (·.zeros m.selector)
    reads := m.reads ++ sites.flatMap (·.reads m.selector) }

/-- The former and the recursor of the empty rule. -/
def emptySites : List Site := [⟨14, 266, 276⟩, ⟨41, 352, 276⟩]

/-- The former and the recursor of the two header rows. -/
def directSites : List Site := [⟨14, 272, 282⟩, ⟨54, 358, 282⟩]
def propSites : List Site := [⟨14, 275, 285⟩, ⟨54, 361, 285⟩]

/-- The constructor of each loop row. -/
def nullarySites : List Site := [⟨77, 341, 351⟩]
def unarySites : List Site := [⟨77, 453, 463⟩]
def fieldSites : List Site := [⟨78, 427, 437⟩]

def emptyRule : Member := publishing Family.Empty.rule emptySites

def headers : List Member :=
  [publishing Family.Constructors.admDirect directSites, publishing Family.Constructors.admProp propSites]

def loop : List Member :=
  [publishing Family.Constructors.nullary nullarySites, publishing Family.Constructors.unary unarySites,
    publishing Family.Constructors.field fieldSites, Family.Constructors.start]

/-- The field row with the read of its field type's set. The inventory of the
constructor rules already lists the comparison with the setup digest. -/
def fieldType : Member :=
  { Family.Constructors.ctorField with
    reads := setAt 3 (c 12) 124 :: Family.Constructors.ctorField.reads }

/-- Every row that answers the buses of the direct rules has these sites, and
so has AIR 213 for the empty rule. -/
def checkInventory (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 51 loop && Judgment.Normal.checkBus key 52 headers &&
    Judgment.Normal.checkBus key 54 [fieldType] &&
    key.circuit.airs.all fun a => a.id != 213 || emptyRule.matches a

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkInventory

end VLean.K.AxiomSets.DirectSupport
