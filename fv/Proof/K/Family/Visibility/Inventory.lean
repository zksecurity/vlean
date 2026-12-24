import Proof.K.Family.Fields
import Proof.K.Family.Direct.Helpers
import Proof.K.Judgment.Grouped.Apps

/-! The rows that close a minor premise in the exported K circuit.

* The two `ClosePi` rules (bus 62) in AIR 218, `Rule::construction` in
  `crates/vlean-circuit/src/rule.rs`.
* The `family-ctor` member of AIR 212, `Rule::family_constructor` and
  `Rule::family_minor` in `crates/vlean-circuit/src/rule/family.rs`. It is
  listed by its FamilyChain provider (bus 71), whose other provider is the
  chain start in the `adm-family` member of the same AIR.

The lists name what the proofs read. See docs/rules.md §3.9 and §9.3. -/

set_option autoImplicit false
namespace VLean.K.Family.Visibility
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record previous childDifference checkBus)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `close-pi-nil`: the term 16 and the empty array 25. -/
def closeNil : Member where
  air := 218
  selector := 0
  mult := 103
  bus := 62
  message := [c 16, c 25, c 16]
  zeros := [on 0 (c 26)]
  reads := [record 0 5 25 7]
  splits := []

/-- `close-pi-snoc`: the array 94 extends 69 by the variable 85, of depth 41
and type 16. The body 32 abstracts the variable in the term 44, has free
variable bound 38 at most 41, and the Pi 76 over it is closed over 69 into 60. -/
def closeSnoc : Member where
  air := 218
  selector := 1
  mult := 104
  bus := 62
  message := [c 44, c 94, c 60]
  zeros := [eq 1 95 (k 1), eq 1 96 (c 69), eq 1 97 (c 85), eq 1 86 (k 1), eq 1 87 (c 41),
    on 1 (c 54), eq 1 26 (k 1), eq 1 27 (c 53), eq 1 28 (c 85), eq 1 77 (k 6), eq 1 79 (c 32)]
  reads := [record 1 5 25 7, record 1 3 32 9, record 1 5 53 7, record 1 3 76 9, record 1 3 85 9,
    record 1 5 94 7, need 1 11 [c 44, c 25, c 41, k 0, c 32], need 1 62 [c 76, c 69, c 60]]
  splits := [⟨c 1, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩]

def closeMembers : List Member := [closeNil, closeSnoc]

/-- The start of a constructor chain in `adm-family`, at constructor index zero. -/
def chainStart : Member where
  air := 212
  selector := 0
  mult := 765
  bus := 71
  message := [c 22, c 296, c 219, c 348, c 226, c 202, c 29, c 233, c 89, c 216, c 62, c 159, c 334,
      c 92, c 166, c 269, c 287, c 117, c 124, c 11, c 257, c 372, c 114] ++
    (List.range' 425 8).map c ++ [k 0, c 552, k 0, k 1, k 1] ++ (List.range' 512 8).map c ++
    (List.range' 544 8).map c
  zeros := []
  reads := []
  splits := []

/-- `family-ctor`. Fields at_result 11, block 31, domains 103, erasable 110,
fields 113 with bound 119, hyps 141, j 163, l 199, minor_binders 218,
minor_result 225, minor_ty 234, motive 250, prefix 286 with bound 292, ready
317, result_indices 361 and rank 424. The rank of premise [2] is at 456. The
bit 461 selects the larger of the two bounds, which is `292 + 462`. -/
def constructor : Member where
  air := 212
  selector := 1
  mult := 784
  bus := 71
  message := [c 31, c 338, c 279, c 409, c 286, c 259, c 38, c 293, c 148, c 269, c 96, c 243, c 402,
      c 151, c 250, c 320, c 329, c 199, c 206, c 20, c 317, c 424, c 266] ++
    (List.range' 431 8).map c ++
    [k 1 +ₑ c 163, c 570, c 160 +ₑ c 478 +ₑ c 566 *ₑ k (-1), c 567, c 568] ++
    (List.range' 514 8).map c ++ (List.range' 556 8).map c
  zeros := [eq 1 226 (k 4), eq 1 227 (c 11), on 1 (c 461 *ₑ (k (-1) +ₑ c 461)),
    on 1 (c 461 *ₑ (c 119 +ₑ c 292 *ₑ k (-1)) -ₑ c 462)]
  reads := [record 1 5 113 7, record 1 3 225 9, need 1 60 [c 113, c 141, c 218],
    need 1 61 [c 250, c 361, c 11], need 1 62 [c 225, c 218, c 234], need 1 64 [c 113, c 292],
    need 1 64 [c 141, c 292 +ₑ c 462], need 1 66 [c 31, c 113, c 103, c 361, c 199, c 110, c 456]]
  splits := [natural 1 163, natural 1 424, ⟨c 1, childDifference 424 456, 457, 458⟩,
    ⟨c 1, c 119 *ₑ k (-1) +ₑ c 292 +ₑ c 462 *ₑ k 2, 463, 464⟩,
    ⟨c 1, c 317 +ₑ c 456 *ₑ k (-1), 472, 473⟩]

def chainMembers : List Member := [chainStart, constructor]

/-- Classify every interaction on the ClosePi and FamilyChain buses. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 62 closeMembers && checkBus key 71 chainMembers

/-- The checks of the exported key that the visibility of fields relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  fields : Fields.Checks key
  abs : Abstraction.checkInventory key = true
  concat : Judgment.Stuck.checkConcat key = true
  apps : Judgment.Grouped.checkApps key = true
  helpers : Direct.checkHelpers key = true

/-- The judgment inventory has all but four of the checks. -/
theorem Checks.of_inventory {key : OracleCircuit} (inv : Judgment.Inventory key)
    (rows : checkInventory key = true) (fields : Fields.checkInventory key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (helpers : Direct.checkHelpers key = true) : Checks key :=
  ⟨rows, .of_inventory inv fields predicates, inv.abs, inv.concat, inv.grouped.apps, helpers⟩

theorem Checks.close {key : OracleCircuit} (h : Checks key) : checkBus key 62 closeMembers = true :=
  (Bool.and_eq_true_iff.mp h.rows).1

theorem Checks.chain {key : OracleCircuit} (h : Checks key) : checkBus key 71 chainMembers = true :=
  (Bool.and_eq_true_iff.mp h.rows).2

end VLean.K.Family.Visibility
