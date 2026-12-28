import Proof.K.Judgment.Normal.Routing

/-! The block specification prefix, production AIR 208 (`block-spec-prefix`),
the only provider of bus 250.

Rust: `crates/vlean-circuit/src/hash_air.rs`, `block_spec_prefix`. A row holds
the three scalars of a block header, an index and a state. At index zero the
state is the hash of the header `[52, u, params, count]`. At any other index
the row asks bus 250 for the state at the previous index and compresses it
with one more digest.

Columns: 0 the row selector, 1 to 3 the scalars `u`, `params` and `count`,
4 the index, 5 and 6 its limbs, 7 the indicator that the index is zero and 8
the inverse of the index, 9 the selector of the base case, 10 the state, 18
the hash of the header, 26 the previous state, 34 the absorbed digest, 42 the
compression of the two, 50 the provider multiplicity. The lists below name
only what the proofs read. The two limbs of the index are not among them. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl
open LevelNorm (Member on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Eight consecutive columns. -/
def cols (start : Nat) : List Swirl.Expr := (List.range' start 8).map c

/-- The selector of a step: the row is selected and its index is not zero. -/
def step : Swirl.Expr := .add (c 0) (.mul (c 9) (k (-1)))

/-- The hash of the block header, from the zero state, on a base row. -/
def headerRequest : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ [k 52, c 1, c 2, c 3, k 0, k 0, k 0, k 0] ++ cols 18, c 9, 1⟩

/-- The state at the previous index, on a step row. -/
def priorRequest : Interaction :=
  ⟨250, [c 1, c 2, c 3, .add (k (-1)) (c 4)] ++ cols 26, step, 1⟩

/-- The compression of the previous state with the digest at column 34. -/
def compressRequest : Interaction :=
  ⟨2, cols 26 ++ cols 34 ++
    (List.range 8).map (fun i => .add (c (42 + i)) (.mul (c (26 + i)) (k (-1)))), step, 1⟩

/-- `block-spec-prefix`, AIR 208. -/
def prefixRow : Member where
  air := 208
  selector := 0
  mult := 50
  grouped := false
  bus := 250
  message := [c 1, c 2, c 3, c 4] ++ cols 10
  zeros := [on 0 (.mul (c 4) (c 7)),
      on 0 (.sub (.mul (c 4) (c 8)) (.add (k 1) (.mul (c 7) (k (-1))))),
      .sub (.mul (c 0) (c 7)) (c 9)] ++
    (List.range 8).map (fun i => .mul (c 9) (.sub (c (10 + i)) (c (18 + i)))) ++
    (List.range 8).map (fun i => .mul step (.sub (c (42 + i)) (c (10 + i))))
  reads := [headerRequest, priorRequest, compressRequest]
  splits := []

/-- Every interaction on bus 250 is a request with a bit count or the provider
of AIR 208, and that AIR has the listed gate, polynomials and requests. -/
def checkInventory (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 250 [prefixRow]

end VLean.K.Nested.Formation.SourceGroup
