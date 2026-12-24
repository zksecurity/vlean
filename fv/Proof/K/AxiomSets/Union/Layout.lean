import Proof.K.AxiomSets.Opening

/-! Layouts of the union, counted subset and prefix member registers in
`crates/vlean-circuit/src/axiom.rs`. Each union block checks one subset. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Union

open Swirl LevelMax

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def memberRow : Member :=
  { prefixRow with mult := 209, message := c 1 :: words 29 }

def subsetPrefix : Interaction :=
  ⟨35, c 1 :: c 5 :: words 11 ++ words 19, c 10, 1⟩

def memberRead (id gate : Nat) : Interaction :=
  ⟨36, c id :: words 11, c gate, 1⟩

def previousSubset : Interaction :=
  ⟨37, [c 1, c 2, c 3, c 4, predExpr (c 5)], c 10, 1⟩

def choiceFlag (i : Nat) : Swirl.Expr :=
  c 0 *ₑ (c (27 + i) *ₑ predExpr (c (27 + i)))

def choiceGate (i : Nat) : Swirl.Expr :=
  c 0 *ₑ c (27 + i) -ₑ c (30 + i)

def choiceSum : Swirl.Expr :=
  c 0 *ₑ ((c 27 +ₑ c 28 +ₑ c 29) -ₑ c 10)

def subsetRow : Member :=
  ⟨20, false, 0, 33, [c 1, c 2, c 3, c 4, c 5],
    zeroTest (c 0) (c 5) 8 9 ++ [c 0 *ₑ minus (k 1) (c 8) -ₑ c 10, choiceSum] ++
    (List.range 3).map choiceFlag ++ (List.range 3).map choiceGate,
    [subsetPrefix, memberRead 2 30, memberRead 3 31, memberRead 4 32, previousSubset],
    [⟨c 0, c 5, 6, 7⟩]⟩

def compared (base : Nat) : List Nat := [base + 33, base + 67, base + 101, base + 135]

def remaining (base n : Nat) : Swirl.Expr :=
  ((compared base).take n).foldl (fun g i => minus g (c i)) (c 0)

def comparisonBase (base j : Nat) : Nat := base + 10 + 34 * j

def difference (base j i : Nat) : Swirl.Expr :=
  if j = 0 then .param (353 + 2 * i) +ₑ c (base + 2 + i)
  else minus (c (base + 2 + i)) (c (base + 2 + 34 * j + i))

def comparisonZeros (base j i : Nat) : List Swirl.Expr :=
  let slot := comparisonBase base j + 3 * i
  let gate := if i = 0 then remaining base j else c (slot - 1)
  zeroTest gate (difference base j i) slot (slot + 1) ++
  [gate *ₑ c slot -ₑ c (slot + 2)]

def requiresOpen (base : Nat) : Swirl.Expr :=
  remaining base 4 *ₑ (c (base + 1) -ₑ k 1)

def recordRead (id : Swirl.Expr) (base : Nat) : Interaction :=
  ⟨34, id :: c base :: c (base + 1) :: words (base + 2), c 0, 1⟩

def subsetRead (base : Nat) (source a b d : Swirl.Expr) : Interaction :=
  ⟨37, [source, a, b, d, c base], remaining base 4, 1⟩

def unionBlocks : List (Nat × Swirl.Expr × Swirl.Expr × Swirl.Expr × Swirl.Expr) :=
  [(5, c 2, c 1, k 0, k 0), (141, c 3, c 1, k 0, k 0),
    (277, c 4, c 1, k 0, k 0), (413, c 1, c 2, c 3, c 4)]

def unionRow : Member :=
  ⟨19, false, 0, 549, [c 1, c 2, c 3, c 4],
    unionBlocks.flatMap (fun (base, _, _, _, _) =>
      requiresOpen base :: (List.range 4).flatMap (fun j =>
        (List.range 8).flatMap (comparisonZeros base j))),
    unionBlocks.flatMap (fun (base, source, a, b, d) =>
      [recordRead source base, recordRead a (base + 34), recordRead b (base + 68),
        recordRead d (base + 102), subsetRead base source a b d]), []⟩

/-- Check the unique provider layouts and every request count on these buses. -/
def checkRequests (key : OracleCircuit) : Bool :=
  checkBus key 36 [memberRow] && checkBus key 37 [subsetRow] && checkBus key 38 [unionRow]

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkRequests

end VLean.K.AxiomSets.Union
