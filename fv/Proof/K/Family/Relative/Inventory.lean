import Proof.K.Slot.FamilyIds.Inventory

/-! The rows that compute the digest of a term relative to a block.

`term` and `reference` in `crates/vlean-circuit/src/interface.rs` build these
rows. AIRs 76 to 85 are the only providers of bus 136, one for each constructor
of a closed term. A message on this bus holds the admission rank of the block,
the index of the term and its digest.

A term without a child and without a reference has its closed digest. Every
other row requests the digests of its children at its own rank. A constant and
the owner of a projection enter by the digest of a reference. This is the hash of
the coordinates of the member under tag 60 if the record of the slot has the rank
of the block. Otherwise it is the address of the slot. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl
open LevelNorm (Member on eq need)
open Judgment.Normal (checkBus)
open Nested.Publication (digest headerCall)
open Family.Direct (setupStep shifted)
open Slot.FamilyIds (absorb same)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A provider with the rank in column 1, the term in column 2, its record from
column 3 and its digest at `out`. -/
def row (air : Nat) (tag : F) (out : Nat) (zeros : List Swirl.Expr) (reads : List Interaction) : Member where
  air := air
  selector := 0
  bus := 136
  message := [c 1, c 2] ++ digest out
  zeros := (if tag = 0 then on 0 (c 3) else eq 0 3 (k tag)) :: zeros
  reads := need 0 3 (c 2 :: (List.range' 3 8).map c) :: reads
  splits := []
  mult := out + 8
  grouped := false

/-- The request for the digest of the child in column `id`. -/
def child (id at_ : Nat) : Interaction := need 0 136 ([c 1, c id] ++ digest at_)

/-- Column 36 holds one if the record of the slot in column 4 has the rank of
the block. The digest at 56 is the difference between the local reference at 40
and the address at 48, or zero. -/
def referenceZeros : List Swirl.Expr :=
  same 1 17 34 ++ [c 0 *ₑ c 34 -ₑ c 36] ++
    (List.range 8).map fun i => c 36 *ₑ (c (40 + i) +ₑ c (48 + i) *ₑ k (-1)) -ₑ c (56 + i)

def coordinatesTake : Interaction := ⟨132, [c 1, c 4, c 37, c 38, c 39], c 36, 1⟩

/-- The hash of the coordinates under tag 60. -/
def localHash : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ [k 60, c 37, c 38, c 39, k 0, k 0, k 0, k 0] ++ digest 40, c 36, 1⟩

def addressTake : Interaction := ⟨28, c 4 :: digest 48, c 0 +ₑ c 36 *ₑ k (-1), 1⟩

def referenceReads : List Interaction :=
  [need 0 7 (c 4 :: (List.range' 11 23).map c), coordinatesTake, localHash, addressTake]

/-- The digest of the reference. -/
def reference : List Swirl.Expr := shifted 48 56

/-- A term that has its closed digest. -/
def leaf (air : Nat) (tag : F) : Member := row air tag 11 [] [need 0 29 (c 2 :: digest 11)]

def constant : Member :=
  row 78 3 80 referenceZeros (referenceReads ++
    [need 0 31 (c 5 :: digest 64), setupStep (c 0) 5 reference 72, absorb 0 72 64 80])

/-- An application, a lambda or a pi, with its header in setup slot `slot`. -/
def binary (air : Nat) (tag : F) (slot : Nat) : Member :=
  row air tag 35 [] [child 4 11, child 5 19, setupStep (c 0) slot (digest 11) 27, absorb 0 27 19 35]

def letE : Member :=
  row 82 7 51 [] [child 4 11, child 5 19, child 6 27, setupStep (c 0) 9 (digest 11) 35,
    absorb 0 35 19 43, absorb 0 43 27 51]

/-- The compression of the reference into the state at 72. -/
def ownerHash : Interaction :=
  need 0 2 (digest 72 ++ reference ++ (List.range 8).map fun i => c (80 + i) +ₑ c (72 + i) *ₑ k (-1))

def proj : Member :=
  row 83 8 88 referenceZeros (referenceReads ++
    [child 6 64, headerCall 0 [k 23, c 5, k 0, k 0, k 0, k 0, k 0, k 0] 72, ownerHash, absorb 0 80 64 88])

def leaves : List Member := [leaf 76 0, leaf 77 2, leaf 84 9, leaf 85 10]
def binaries : List Member := [binary 79 4 6, binary 80 5 7, binary 81 6 8]
def terms : List Member := leaves ++ binaries ++ [constant, letE, proj]

/-- AIRs 76 to 85 have these contents, and bus 136 has no other provider. -/
def checkInventory (key : OracleCircuit) : Bool := checkBus key 136 terms

end VLean.K.Family.Relative
