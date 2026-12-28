import Proof.K.Nested.RootWalk.Contains
import Proof.K.ExportCore.Inventory

/-! The providers of the constructor field fold in the exported K circuit.

AIR 232 (`group-family-fields`) has the members `family-fields-nil`,
`family-fields-prop` and `family-fields-snoc`, the only providers of the
FamilyFields bus 66. Its rows are written by `Rule::family_fields` in
`crates/vlean-circuit/src/rule/family.rs`. The LvlLeq bus 22 has the eight
members of AIR 230 (`group-level-geq`, `Rule::level_geq` in
`rule/order.rs`) and the rank-zero import of AIR 44 (`judgment.rs`).

A schema lays its fields out in alphabetical order after the selectors. The
lists name what the proofs read. See docs/rules.md §9.3 and §5. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl
open LevelNorm (Member Split on eq need natural notKind)
open Judgment.Normal (record checkBus)
open Judgment.Stuck (OptionalRed child)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `family-fields-nil`. Fields block 3, domains 10, fields 17, l 24,
result_indices 31, rank 38. Both arrays are empty. -/
def nil : Member where
  air := 232
  selector := 0
  mult := 126
  bus := 66
  message := [c 3, c 17, c 10, c 31, c 24, k 1, c 38]
  zeros := [on 0 (c 18), on 0 (c 11)]
  reads := [record 0 5 10 7, record 0 5 17 7]
  splits := [natural 0 38]

/-- The optional reduction of the inferred type 12 to the sort 83. -/
def sortSite : OptionalRed := ⟨12, 83, 115, 118, true⟩

/-- What the two nonempty rules share. Fields A 3, S 12, block 21, domains
28, erasable 35, field_level 38, fields 45, l 52, p 59, prefix_erasable 66,
previous_domains 69, result_indices 76, sort 83, visible 92, x 95 and rank
104. The ranks of premises [0], [1] and [2] are at 109, 112 and 118. Columns
`product` and `product + 1` hold the two products of the erasability bit. -/
def step (sel product : Nat) (zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List Split) : Member where
  air := 232
  selector := sel
  mult := 126 + sel
  bus := 66
  message := [c 21, c 45, c 28, c 76, c 52, c 35, c 104]
  zeros := [eq sel 46 (k 1), eq sel 47 (c 59), eq sel 48 (c 95), eq sel 96 (k 1),
    eq sel 29 (k 1), eq sel 30 (c 69), eq sel 31 (c 3), eq sel 84 (k 2), eq sel 85 (c 38),
    on sel (c 43 *ₑ c 92 -ₑ c product),
    on sel (c 66 *ₑ (c 43 +ₑ c 92 +ₑ c product *ₑ k (-1)) -ₑ c (product + 1)),
    eq sel 35 (c (product + 1))] ++ sortSite.zeros sel ++ zeros
  reads := [record sel 5 28 7, record sel 4 38 7, record sel 5 45 7, record sel 3 83 9,
    record sel 3 95 9, need sel 66 [c 21, c 59, c 69, c 76, c 52, c 66, c 109],
    need sel 18 [c 3, c 12, c 112], sortSite.request sel, need sel 68 [c 76, c 95, c 92]] ++ reads
  splits := [natural sel 104, child (c sel) 104 109, child (c sel) 104 112,
    sortSite.split sel 104] ++ splits

/-- `family-fields-prop`. The result universe is zero. -/
def prop : Member := step 1 121 [] [need 1 16 [c 52]] []

/-- `family-fields-snoc`. The field's universe is at most the result
universe, by an LvlLeq premise whose rank is at 121. -/
def snoc : Member :=
  step 2 124 [] [need 2 22 [c 38, k 0, c 52, k 0, c 121]] [child (c 2) 104 121]

def members : List Member := [nil, prop, snoc]

/-- A member of the comparison group with its rank column. -/
def comparison (sel u v rank : Nat) (zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List Split) : Member where
  air := 230
  selector := sel
  mult := 71 + sel
  bus := 22
  message := [c u, k 0, c v, k 0, c rank]
  zeros := zeros
  reads := reads
  splits := natural sel rank :: splits

/-- A level record. -/
def level (sel start : Nat) : Interaction := record sel 4 start 7

/-- A premise on the comparison bus, both of whose offsets are zero. -/
def leq (sel u v rank : Nat) : Interaction := need sel 22 [c u, k 0, c v, k 0, c rank]

/-- `geq-eq`. Fields n 8, u 15, v 22, rank 29. -/
def geqEq : Member :=
  comparison 0 15 22 29 [] [need 0 142 [c 22, c 8], need 0 142 [c 15, c 8]] []

/-- `geq-zero`. Fields n2 8, u 15, v 22, rank 29. -/
def geqZero : Member :=
  comparison 1 15 22 29 [on 1 (c 9)] [level 1 8, need 1 142 [c 15, c 8]] []

/-- `geq-max-r` and `geq-imax-r`. Fields a 8, b 15, n1 22, n2 29, u 36, v 43,
rank 50. The normal form `n2` is a node `tag` of `a` and `b`. -/
def geqRight (sel : Nat) (tag : F) : Member :=
  comparison sel 36 43 50 [eq sel 30 (k tag), eq sel 31 (c 8), eq sel 32 (c 15)]
    [level sel 29, need sel 142 [c 43, c 22], need sel 142 [c 36, c 29],
      leq sel 8 22 55, leq sel 15 22 58]
    [child (c sel) 50 55, child (c sel) 50 58]

/-- `geq-max-l`. Fields a 8, b 15, c 22, n1 29, n2 36, u 43, v 50, rank 57. -/
def geqMaxLeft : Member :=
  comparison 3 43 50 57 (notKind 3 37 3 62 ++ [eq 3 30 (k 3), eq 3 31 (c 8), eq 3 32 (c 15),
      on 3 ((c 8 *ₑ k (-1) +ₑ c 22) *ₑ (c 15 *ₑ k (-1) +ₑ c 22))])
    [level 3 29, level 3 36, need 3 142 [c 50, c 29], need 3 142 [c 43, c 36], leq 3 36 22 64]
    [child (c 3) 57 64]

/-- `geq-imax-l`. Fields a 8, b 15, n1 22, n2 29, u 36, v 43, rank 50. -/
def geqIMaxLeft : Member :=
  comparison 5 36 43 50 (notKind 5 30 3 55 ++ notKind 5 30 4 57 ++
      [eq 5 23 (k 4), eq 5 24 (c 8), eq 5 25 (c 15)])
    [level 5 22, level 5 29, need 5 142 [c 43, c 22], need 5 142 [c 36, c 29], leq 5 29 15 59]
    [child (c 5) 50 59]

/-- `geq-offset`. Fields b1 8, b2 15, k1 22, k2 25, n1 28, n2 35, u 42, v 49,
rank 56. Column 67 tells whether `b2` is `zero`; off it the bases agree. -/
def geqOffset : Member :=
  comparison 6 42 49 56 (notKind 6 36 3 61 ++ notKind 6 36 4 63 ++ notKind 6 29 4 65 ++
      [on 6 (c 16 *ₑ c 67), on 6 ((k 1 +ₑ c 67 *ₑ k (-1)) *ₑ (c 8 +ₑ c 15 *ₑ k (-1)))])
    [level 6 15, level 6 28, level 6 35, need 6 142 [c 49, c 28], need 6 142 [c 42, c 35],
      need 6 112 [c 28, c 8, c 22], need 6 112 [c 35, c 15, c 25]]
    [natural 6 22, natural 6 25, ⟨c 6, c 22 +ₑ c 25 *ₑ k (-1), 69, 70⟩]

/-- `geq-succ`. Fields b1 8, b2 15, k 22, n1 25, n2 32, u 39, v 46, rank 53. -/
def geqSucc : Member :=
  comparison 7 39 46 53 (notKind 7 33 3 58 ++ notKind 7 33 4 60 ++ notKind 7 26 4 62)
    [level 7 25, level 7 32, need 7 142 [c 46, c 25], need 7 142 [c 39, c 32],
      need 7 112 [c 25, c 8, c 22], need 7 112 [c 32, c 15, c 22], leq 7 15 8 66]
    [natural 7 22, ⟨c 7, k (-1) +ₑ c 22, 64, 65⟩, child (c 7) 53 66]

/-- The comparison rules of this batch. -/
def comparisons : List Member :=
  [geqEq, geqZero, geqRight 2 3, geqMaxLeft, geqRight 4 4, geqIMaxLeft, geqOffset, geqSucc]

/-- The hash chain of an imported comparison: its fact, address and core. -/
def importRoute : ExportCore.Route :=
  ⟨44, 0, 119, 1, 0, 0, .chain 0 (.row 50) (.params 304) (.params 352) 58⟩

/-- The rank-zero import of a comparison. Fields position 1, left 2, right 3,
kl 4 and kr 5, then the digests of the two levels at 10 and 18. -/
def imported : Member where
  air := 44
  selector := 0
  mult := 82
  grouped := false
  bus := 22
  message := [c 2, c 4, c 3, c 5, k 0]
  zeros := []
  reads := [need 0 30 (c 2 :: (List.range' 10 8).map c),
    need 0 30 (c 3 :: (List.range' 18 8).map c),
    need 0 2 (List.replicate 8 (k 0) ++ [k 90, k 5, c 4, c 5, k 0, k 0, k 0, k 0] ++
      (List.range' 26 8).map c),
    importRoute.rowStep 26 (.row 10), importRoute.rowStep 34 (.row 18),
    importRoute.seedStep 256 (.row 42) 50, importRoute.headerStep (.row 50) 58,
    importRoute.rowStep 58 (.params 304), importRoute.rowStep 66 (.params 352),
    ⟨119, c 1 :: (List.range' 74 8).map c, .neg (c 0), 1⟩]
  splits := [⟨c 0, c 4, 6, 7⟩, ⟨c 0, c 5, 8, 9⟩]

/-- Classify every interaction on the FamilyFields bus. -/
def checkFields (key : OracleCircuit) : Bool := checkBus key 66 members

/-- Classify every interaction on the LvlLeq bus. -/
def checkComparisons (key : OracleCircuit) : Bool := checkBus key 22 (imported :: comparisons)

/-- The three buses whose providers are read for the first time here. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkFields key && checkComparisons key && Nested.RootWalk.checkContains key

end VLean.K.Family.Fields
