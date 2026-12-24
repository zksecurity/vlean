import Proof.K.Judgment.Normal.Inventory
import Proof.K.GroupedExport.Inventory

/-! The empty-family rule of AIR 213, selected by column 0. One row reads
the former and the recursor, and exports both. The lists below name the
polynomials, requests and range checks that the admission proof uses, in
the form in which they occur in the exported AIR.

Rust: `crates/vlean-circuit/src/rule/inductive.rs`, `Rule::empty_admission`,
with `Rule::direct_span`, `Rule::inductive_header`, `Rule::recursor_result`
and `Rule::publish_inductive`. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record childDifference previous)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A stored record whose identifier is at `id` and whose fields start at `start`. -/
def pinned (bus id start width : Nat) : Interaction :=
  need 0 bus (c id :: (List.range' start width).map c)

/-- One compression whose left state is the setup digest at `slot`. The setup
stores each limb next to its negation. -/
def setupStep (count : Swirl.Expr) (slot : Nat) (right : List Swirl.Expr) (out : Nat) :
    Interaction :=
  ⟨2, ((List.range 8).map fun i => .param (16 * slot + 2 * i)) ++ right ++
    (List.range 8).map fun i => .param (16 * slot + (2 * i + 1)) +ₑ c (out + i), count, 1⟩

def cols (start : Nat) : List Swirl.Expr := (List.range 8).map fun i => c (start + i)

/-- The payload of an address: the committed interface at `state`, corrected
by the eight columns at `shift`. -/
def shifted (state shift : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => c (state + i) +ₑ c (shift + i)

/-- The recursor's name absorbs the former's name after the header of the
string `rec`. -/
def nameHash : Interaction := setupStep (c 0) 12 (cols 16) 124

/-- A member's interface commitment is made on a public row: the block
header at slot 17, the block root 232 and the seal 288 of the last rank. -/
def interfaceSteps (visible state : Nat) : List Interaction :=
  [⟨139, c 68 :: cols 288, c 0 *ₑ c visible, 1⟩, setupStep (c 0 *ₑ c visible) 17 (cols 232) state,
    { GroupedExport.compressStep 0 state 288 (state + 8) with count := c 0 *ₑ c visible }]

/-- The hashes of the declaration: the block's specification 183 and root
232, the interface under each member's privacy flag, and the two addresses. -/
def commitments : List Interaction :=
  [setupStep (c 0) 13 (cols 16) 175, GroupedExport.compressStep 0 175 167 183,
    GroupedExport.hashRequest 0 11 167,
    GroupedExport.headerStep 0 52 10 [k 0, k 1, k 0, k 0, k 0, k 0] 224,
    GroupedExport.compressStep 0 224 183 232,
    need 0 127 [c 8, c 286], need 0 127 [c 35, c 362]] ++
  interfaceSteps 287 296 ++ interfaceSteps 363 364 ++
  [setupStep (c 0) 14 (shifted 304 312) 320, setupStep (c 0) 15 (shifted 372 380) 388]

/-- The privacy flag selects between the interface and the block root. -/
def privacyZeros (flag visible state shift : Nat) : List Swirl.Expr :=
  on 0 ((k 1 +ₑ c flag *ₑ k (-1)) -ₑ c visible) ::
    (List.range 8).map fun i =>
      on 0 (c flag *ₑ (c (232 + i) +ₑ c (state + i) *ₑ k (-1)) -ₑ c (shift + i))

/-- The rule at the stage provider, which carries the admission rank 68.

Fields: former slot 8, recursor slot 35, first rank 32, last rank 68, sort of
the recursor type 59, checking rank 132. Records of the recursor type: the
type 81, its motive 89, the major 97, the motive's sort 110, the remaining
product 135, its body 143, the motive variable 151, the major variable 159.
Level array of the major 105, level of the motive 118. -/
def rule : Member where
  air := 213
  selector := 0
  mult := 437
  bus := 26
  message := [c 8, c 68]
  zeros := [
    -- the two slots
    eq 0 9 (k 4), eq 0 36 (k 6), eq 0 37 (k 1 +ₑ c 10), on 0 (c 13), on 0 (c 40),
    eq 0 15 (c 68), eq 0 42 (c 68),
    -- the former is a sort, and the recursor's type has a sort
    eq 0 73 (k 2), eq 0 60 (k 2),
    -- the motive
    eq 0 81 (k 6), eq 0 89 (k 6), eq 0 97 (k 3), eq 0 98 (c 8), eq 0 108 (c 10),
    eq 0 110 (k 2), eq 0 118 (k 1), on 0 (c 119),
    -- the result
    eq 0 135 (k 6), eq 0 136 (c 90), eq 0 143 (k 4), on 0 (c 151), eq 0 152 (k 1),
    on 0 (c 159), on 0 (c 160),
    -- no K rule
    on 0 (k 0 -ₑ c 265), (c 0 *ₑ (k 1 +ₑ c 265 *ₑ k (-1))) *ₑ c 433] ++
    (List.range 8).map (fun i => eq 0 (43 + i) (c (124 + i))) ++
    (List.range 8).map (fun i => eq 0 (320 + i) (c (24 + i))) ++
    (List.range 8).map (fun i => eq 0 (388 + i) (c (51 + i))) ++
    privacyZeros 286 287 304 312 ++ privacyZeros 362 363 372 380
  reads := [record 0 7 8 24, record 0 7 35 24, need 0 59 [k 1, k 0, c 32, c 68],
    need 0 127 [c 8, k 0], need 0 127 [c 35, k 0],
    record 0 3 59 9, need 0 18 [c 38, c 59, c 132],
    pinned 3 11 73 8, pinned 3 38 81 8, pinned 3 82 89 8, pinned 3 90 97 8, pinned 6 99 105 5,
    need 0 48 [c 99, k 1], pinned 3 91 110 8, pinned 4 111 118 6,
    pinned 3 83 135 8, pinned 3 137 143 8, pinned 3 144 151 8, pinned 3 145 159 8, nameHash] ++
    commitments
  splits := [⟨c 0, c 32, 33, 34⟩, natural 0 68, ⟨c 0, previous 68, 71, 72⟩,
    ⟨c 0, childDifference 68 132, 133, 134⟩]

/-- The records that the row provides, and the columns of their multiplicities:
stages, package data, RecK, the declaration ledger, addresses, admission
ranks, constant types and the two exports. -/
def publications : List (Interaction × Nat) :=
  [⟨130, [k 0, c 8, c 32, c 68]⟩, ⟨130, [k 0, c 35, c 32, c 68]⟩,
    ⟨84, [c 8, k 0, k 0, k 0, k 0, c 68]⟩, ⟨81, [c 35, k 1, k 0, c 68]⟩, ⟨83, [c 35, k 0, c 68]⟩,
    ⟨132, [c 68, c 8, k 0, k 0, k 0]⟩, ⟨28, (c 8 :: (List.range' 320 8).map c)⟩,
    ⟨45, (c 8 :: (List.range' 344 8).map c)⟩, ⟨26, [c 8, c 68]⟩, ⟨24, [c 8, c 10, c 11, c 68]⟩,
    ⟨132, [c 68, c 35, k 2, k 0, k 0]⟩, ⟨28, (c 35 :: (List.range' 388 8).map c)⟩,
    ⟨45, (c 35 :: (List.range' 412 8).map c)⟩, ⟨26, [c 35, c 68]⟩,
    ⟨24, [c 35, c 37, c 38, c 68]⟩].zipIdx.map
    fun ((bus, message), i) => (⟨bus, message, .neg (c (429 + i)), 0⟩, 429 + i)

/-- Every publication is present and is switched off when the rule is not selected. -/
def publishes (a : Air) : Bool :=
  publications.all fun (it, mult) => a.interactions.contains it &&
    a.zeros.contains ((k 1 -ₑ c 0) *ₑ c mult)

def matchesAir (a : Air) : Bool := rule.matches a && publishes a

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (·.id == 213) &&
  key.circuit.airs.all fun a => a.id != 213 || matchesAir a

end VLean.K.Family.Empty
