import Proof.K.Slot.FamilyIds.Rows

/-! The rows that publish the members of an ordinary staged block, with the
set of the block. `publish_family_member` in
`crates/vlean-circuit/src/rule/family.rs` unites this set with the set of the
member's type and requires the result to be the same set, and
`family_constructor` does the same for the computation rule.
`publish_inductive_member` in `rule/inductive.rs` compares the digest of the
set in the member's slot with the digest of the block's set. The three
publications are in AIR 212: selector 0 for the inductive type and the
recursor, selector 1 for the constructor. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Staged
open Swirl
open LevelNorm (Member eq need)
open Judgment.Normal (record)
open Nested.Header (contains)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A record whose identifier is in another column than its fields. -/
def recordAt (gate bus id start width : Nat) : Interaction :=
  need gate bus (c id :: (List.range' start width).map c)

/-- The union of the set in column `set` with the set in column `other`,
where the result is the first set. -/
def absorbs (gate set other : Nat) : Interaction :=
  need gate 38 [c set, c set, c other, k 0]

/-- The columns of one publication: the record of the block's set, the slot,
the fields of the type's record, and the fields of the record of the slot's
set. The slot has its type at offset 3 and its set at offset 6. -/
structure Place where
  gate : Nat
  set : Nat
  slot : Nat
  type : Nat
  own : Nat
  deriving DecidableEq

def former : Place := ⟨0, 11, 29, 588, 596⟩
def recursor : Place := ⟨0, 11, 233, 680, 688⟩
def ctor : Place := ⟨1, 20, 166, 603, 611⟩

def places : List Place := [former, recursor, ctor]

/-- The digest of the slot's set is the digest of the block's set. -/
def Place.zeros (p : Place) : List Swirl.Expr :=
  (List.range 8).map fun i => eq p.gate (p.own + 2 + i) (c (p.set + 3 + i))

def Place.reads (p : Place) : List Interaction :=
  [record p.gate 34 p.set 11, record p.gate 7 p.slot 24, recordAt p.gate 3 (p.slot + 3) p.type 8,
    absorbs p.gate p.set (p.type + 7), recordAt p.gate 34 (p.slot + 6) p.own 10]

def Place.rule (p : Place) : Member :=
  Slot.FamilyIds.rule 212 p.gate p.zeros p.reads []

/-- The computation rule in column 368 of a constructor row. -/
def equation : Member :=
  Slot.FamilyIds.rule 212 1 [] [record 1 3 368 9, absorbs 1 20 376] []

def rows : List Member := places.map Place.rule ++ [equation]

def checkInventory (key : OracleCircuit) : Bool :=
  rows.all fun m => (key.circuit.airs[m.air]?).any (contains m)

end VLean.K.AxiomSets.Staged
