import Proof.K.Nested.Header.Inventory

/-! The three rows of an ordinary staged block in the K circuit: the seal
`adm-family-block` (AIR 213, selector 4), the member `adm-family` (AIR 212,
selector 0) and the constructor `family-ctor` (AIR 212, selector 1), with
every interaction on the buses that tie them together.

`crates/vlean-circuit/src/rule/family.rs` builds the rows. The seal provides
the state of its block at member 0 once on bus 73 and requests the state
after its last member. Every member row requests the state at its own index
and provides the next one once. The constructors of a member form a chain of
lookups on bus 71, which the member row starts and ends. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record tagTests checkBus)
open Nested.Header (checkSingle splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The shared contexts -/

/-- The context of the block in a seal row: `block, rec_entries, params,
shifted, prefix, motives, minors, l, large, ax, first, ready`, the rank, the
privacy flag and the root. -/
def sealContext : List Nat :=
  [19, 77, 53, 84, 60, 46, 39, 29, 36, 8, 26, 74, 90, 117, 101, 102, 103, 104, 105, 106, 107, 108]

/-- The same context in a member row. -/
def memberContext : List Nat :=
  [22, 296, 219, 348, 226, 202, 159, 117, 124, 11, 76, 257, 372, 433, 425, 426, 427, 428, 429, 430,
    431, 432]

/-- The context of a member in its own row: `block, rec_entries, params,
shifted, prefix, motives, c, r, i, offset, ctors, minors, rhses, ind_const,
motive, rec_applied, rec_const, l, large, ax, ready`, the rank, the number
of indices and the root. -/
def familyContext : List Nat :=
  [22, 296, 219, 348, 226, 202, 29, 233, 89, 216, 62, 159, 334, 92, 166, 269, 287, 117, 124, 11, 257,
    372, 114, 425, 426, 427, 428, 429, 430, 431, 432]

/-- The same context in a constructor row. -/
def ctorContext : List Nat :=
  [31, 338, 279, 409, 286, 259, 38, 293, 148, 269, 96, 243, 402, 151, 250, 320, 329, 199, 206, 20, 317,
    424, 266, 431, 432, 433, 434, 435, 436, 437, 438]

/-! ## The tokens of the member chain -/

def sealStart : List Swirl.Expr :=
  sealContext.map c ++ [k 0, k 0, k 0, k 0, k 1] ++ (List.range' 109 8).map c

def sealEnd : List Swirl.Expr :=
  sealContext.map c ++ [c 23, c 43, c 122, c 120, c 121] ++ (List.range' 101 8).map c

def memberTake : List Swirl.Expr :=
  memberContext.map c ++ [c 89, c 216, c 446, c 444, c 445] ++ (List.range' 436 8).map c

def memberNext : List Swirl.Expr :=
  memberContext.map c ++
    [k 1 +ₑ c 89, c 66 +ₑ c 216, c 457, (c 406 +ₑ c 444) +ₑ c 455 *ₑ k (-1), c 456] ++
    (List.range' 447 8).map c

/-! ## The tokens of a constructor chain -/

def ctorsStart : List Swirl.Expr :=
  familyContext.map c ++ [k 0, c 552, k 0, k 1, k 1] ++ (List.range' 512 8).map c ++
    (List.range' 544 8).map c

def ctorsEnd : List Swirl.Expr :=
  familyContext.map c ++ [c 66, c 435, c 406, c 407, c 408] ++ (List.range' 409 8).map c ++
    (List.range' 417 8).map c

def ctorTake : List Swirl.Expr :=
  ctorContext.map c ++ [c 163, c 497, c 478, c 479, c 480] ++ (List.range' 481 8).map c ++
    (List.range' 489 8).map c

def ctorNext : List Swirl.Expr :=
  ctorContext.map c ++
    [k 1 +ₑ c 163, c 570, (c 160 +ₑ c 478) +ₑ c 566 *ₑ k (-1), c 567, c 568] ++
    (List.range' 514 8).map c ++ (List.range' 556 8).map c

/-! ## The rows -/

/-- `adm-family-block` as the provider of its context on bus 72: `block` 19,
`rec_entries` 77, `motives` 46, `minors` 39, `params` 53, `l` 29, `large` 36,
`first` 26, `ready` 74, rank 90, `private` 117, `is_rec` 120, `erasable` 121. -/
def group : Member where
  air := 213
  selector := 4
  mult := 478
  bus := 72
  message := sealContext.map c ++ [c 120]
  zeros := [eq 4 81 (c 23), eq 4 50 (c 23), on 4 ((k 1 +ₑ c 117 *ₑ k (-1)) -ₑ c 118), eq 4 117 (c 119),
      on 4 (c 119 *ₑ (k (-1) +ₑ c 119)),
      on 4 (c 120 *ₑ (k (-1) +ₑ c 120)), on 4 (c 121 *ₑ (k (-1) +ₑ c 121)),
      on 4 (c 137 *ₑ c 121 -ₑ c 139), on 4 (c 133 *ₑ (c 135 +ₑ c 139) -ₑ c 140),
      on 4 (c 35 *ₑ c 140 -ₑ c 141), eq 4 36 ((c 35 +ₑ c 140) +ₑ c 141 *ₑ k (-1))] ++
    tagTests 4 (k (-1) +ₑ c 23) 133 134 ++ tagTests 4 (c 43) 135 136 ++
    tagTests 4 (k (-1) +ₑ c 43) 137 138
  reads := [record 4 5 19 7, record 4 4 29 7, record 4 5 39 7, record 4 5 46 7, record 4 5 53 7,
    record 4 5 60 7, record 4 5 67 7, record 4 5 77 7, record 4 6 84 6,
    need 4 59 [k 1, c 19, c 26, c 90], need 4 60 [c 53, c 46, c 67], need 4 64 [c 46, c 59],
    need 4 60 [c 67, c 39, c 60], need 4 64 [c 39, c 73], record 4 34 8 11, record 4 34 122 11]
  splits := [natural 4 26, natural 4 74, natural 4 90, splitAt 4 (c 26 *ₑ k (-1) +ₑ c 74) 95,
    splitAt 4 ((k (-1) +ₑ c 74 *ₑ k (-1)) +ₑ c 90) 97, splitAt 4 (k (-1) +ₑ c 23) 99]

/-- The seal as the provider of `BlockDone(block, first, q)`. -/
def done : Member := { group with mult := 480, bus := 67, message := [c 19, c 26, c 90] }

/-- The seal as the provider of `FamilySeal`. -/
def summary : Member :=
  { group with
    mult := 479, bus := 107
    message := [c 19, c 77, c 88, c 57, c 23, c 43, c 120, (c 35 +ₑ c 140) +ₑ c 141 *ₑ k (-1), c 117, c 90] }

/-- `adm-family` as the provider of its context on bus 70: `c` 29, `r` 233,
`i` 89, `offset` 216, `ctors` 62, `rhses` 334, `l` 117, `large` 124, `has_k`
86, `ready` 257, rank 372. -/
def member : Member where
  air := 212
  selector := 0
  mult := 779
  bus := 70
  message := familyContext.map c
  zeros := [eq 0 30 (k 4), eq 0 234 (k 6), on 0 (c 124 *ₑ (k (-1) +ₑ c 124)),
      eq 0 235 (c 31 +ₑ c 124), eq 0 102 (k 3), eq 0 103 (c 29), on 0 (c 380), eq 0 304 (k 3),
      eq 0 305 (c 233), on 0 (c 385), eq 0 352 (c 31), eq 0 66 (c 338),
      on 0 (c 406 *ₑ (k (-1) +ₑ c 406)), on 0 (c 407 *ₑ (k (-1) +ₑ c 407)),
      on 0 (c 408 *ₑ (k (-1) +ₑ c 408)), on 0 (c 444 *ₑ (k (-1) +ₑ c 444)),
      on 0 (c 445 *ₑ (k (-1) +ₑ c 445)), on 0 (c 444 *ₑ c 406 -ₑ c 455),
      on 0 (c 445 *ₑ c 407 -ₑ c 456), on 0 (c 408 *ₑ c 460 -ₑ c 462), on 0 (c 462 *ₑ c 458 -ₑ c 463),
      on 0 (c 122 *ₑ c 463 -ₑ c 464), eq 0 86 (c 464), eq 0 36 (c 372), on 0 (c 34), eq 0 240 (c 372),
      on 0 (c 238)] ++
    tagTests 0 (k (-1) +ₑ c 26) 458 459 ++ tagTests 0 (k (-1) +ₑ c 66) 460 461
  reads := [record 0 5 22 7, record 0 7 29 24, record 0 5 62 7, record 0 4 117 7, record 0 5 159 7,
    record 0 3 166 9, record 0 7 233 24, record 0 5 334 7, record 0 6 348 6,
    record 0 3 101 9, record 0 3 303 9,
    need 0 8 [c 22, c 89, c 101], need 0 6 [c 104, c 377, c 378, c 379, c 380, c 381],
    need 0 8 [c 296, c 89, c 303], need 0 6 [c 306, c 382, c 383, c 384, c 385, c 386],
    need 0 8 [c 202, c 89, c 166], need 0 65 [c 22, c 29, c 372, c 76], need 0 48 [c 348, c 124],
    need 0 127 [c 29, c 433], need 0 127 [c 233, c 433],
    need 0 72 (memberContext.map c ++ [c 434]), need 0 71 ctorsEnd,
    need 0 2 ((List.range' 436 8).map c ++ (List.range' 409 8).map c ++
      (List.range 8).map fun i => c (436 + i) *ₑ k (-1) +ₑ c (447 + i)),
    need 0 38 [c 457, c 446, c 435, k 0]]
  splits := [natural 0 76, natural 0 86, natural 0 89, natural 0 124, natural 0 216, natural 0 257,
    natural 0 372, splitAt 0 ((k (-1) +ₑ c 372) +ₑ c 393 *ₑ k (-1)) 394,
    splitAt 0 (c 257 +ₑ c 393 *ₑ k (-1)) 402, splitAt 0 (c 257 +ₑ c 399 *ₑ k (-1)) 404]

/-- The member row as the start of its constructor chain. -/
def start : Member := { member with mult := 765, bus := 71, message := ctorsStart }

/-- `family-ctor` as the provider of the next state of its chain: `k` 166,
`j` 163, `offset` 269, `ctors` 96, `rhses` 402, `minors` 243, `ctor_entry`
87, `rhs` 368, `minor` 209, `is_rec` 160, `erasable` 110, the number of
fields 117, `ready` 317, rank 424. -/
def ctor : Member where
  air := 212
  selector := 1
  mult := 784
  bus := 71
  message := ctorNext
  zeros := [eq 1 167 (k 5), eq 1 168 (c 40), eq 1 429 (c 430), eq 1 88 (k 3), eq 1 89 (c 166),
      on 1 (c 442), eq 1 173 (c 424), on 1 (c 171), on 1 (c 478 *ₑ (k (-1) +ₑ c 478)),
      on 1 (c 479 *ₑ (k (-1) +ₑ c 479)), on 1 (c 480 *ₑ (k (-1) +ₑ c 480)),
      on 1 (c 160 *ₑ (k (-1) +ₑ c 160)), on 1 (c 478 *ₑ c 160 -ₑ c 566),
      on 1 (c 479 *ₑ c 110 -ₑ c 567), on 1 (c 480 *ₑ c 564 -ₑ c 568)] ++
    tagTests 1 (c 117) 564 565
  reads := [record 1 7 38 24, record 1 7 166 24, record 1 3 87 9, record 1 3 368 9, record 1 3 209 9,
    record 1 5 96 7, record 1 5 113 7, record 1 5 402 7,
    need 1 127 [c 38, c 429], need 1 127 [c 166, c 429],
    need 1 70 (ctorContext.map c), need 1 8 [c 96, c 163, c 87], need 1 8 [c 402, c 163, c 368],
    need 1 8 [c 243, c 163 +ₑ c 269, c 209], need 1 6 [c 90, c 439, c 440, c 441, c 442, c 443],
    need 1 71 ctorTake, need 1 66 [c 31, c 113, c 103, c 361, c 199, c 110, c 456],
    need 1 69 [c 31, c 338, c 279, c 409, c 286, c 259, c 292 +ₑ c 462, c 113, c 103, c 141, c 62, c 345,
      c 160, c 465],
    need 1 2 ((List.range' 481 8).map c ++ (List.range' 174 8).map c ++
      (List.range 8).map fun i => c (481 + i) *ₑ k (-1) +ₑ c (506 + i)),
    need 1 2 ((List.range' 506 8).map c ++ (List.range' 498 8).map c ++
      (List.range 8).map fun i => c (506 + i) *ₑ k (-1) +ₑ c (514 + i)),
    need 1 2 ((List.range' 489 8).map c ++ (List.range' 548 8).map c ++
      (List.range 8).map fun i => c (489 + i) *ₑ k (-1) +ₑ c (556 + i)),
    need 1 78 [c 31, c 169, c 569], need 1 38 [c 570, c 497, c 569, k 0]]
  splits := [natural 1 110, natural 1 148, natural 1 160, natural 1 163, natural 1 206, natural 1 266,
    natural 1 269, natural 1 317, natural 1 424, splitAt 1 (c 317 +ₑ c 444 *ₑ k (-1)) 468,
    splitAt 1 (c 317 +ₑ c 450 *ₑ k (-1)) 470, splitAt 1 (c 317 +ₑ c 456 *ₑ k (-1)) 472,
    splitAt 1 (c 317 +ₑ c 453 *ₑ k (-1)) 474, splitAt 1 (c 317 +ₑ c 465 *ₑ k (-1)) 476]

def rows : List Member := [group, member, ctor]

/-- The contents of a row and the bit constraint of its selector. The
provider register is checked with its bus. -/
def contains (m : Member) (a : Air) : Bool :=
  Range.requestCountBit a.zeros (c m.selector) && m.zeros.all a.zeros.contains &&
    m.reads.all a.interactions.contains && m.splits.all (·.matches a)

/-! ## The buses with one provision for each request -/

/-- A register that counts one or minus one on its selected rows. -/
structure Port where
  air : Nat
  register : Nat
  selector : Nat
  interaction : Interaction
  deriving DecidableEq

def startPort : Port := ⟨213, 304, 4, ⟨73, sealStart, .neg (c 4), 1⟩⟩
def endPort : Port := ⟨213, 306, 4, ⟨73, sealEnd, c 4, 1⟩⟩
def takePort : Port := ⟨212, 82, 0, ⟨73, memberTake, c 0, 1⟩⟩
def nextPort : Port := ⟨212, 85, 0, ⟨73, memberNext, .neg (c 0), 1⟩⟩

def ports : List Port := [startPort, endPort, takePort, nextPort]

/-- Bus 73 has exactly these four registers. -/
def checkChain (key : OracleCircuit) : Bool :=
  checkSingle key 73 &&
  (key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 73 || ports.any fun x => a.id == x.air && n == x.register && it == x.interaction) &&
  ports.all fun x => (key.circuit.airs[x.air]?).any fun a =>
    decide (a.interactions[x.register]? = some x.interaction)

def privateGive : Interaction := ⟨153, [c 19, c 90], .neg (c 4 *ₑ c 119), 1⟩

/-- The only register on bus 153 is the provision of a private seal. -/
def checkPrivate (key : OracleCircuit) : Bool :=
  checkSingle key 153 &&
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 153 || (a.id == 213 && it == privateGive)) &&
  (key.circuit.airs[213]?).any fun a => decide (a.interactions[303]? = some privateGive)

def admissionGive : Interaction := ⟨131, [c 90], .neg (c 4 *ₑ c 118), 1⟩

/-- The seal provides the admission of its rank once, where it is public. -/
def checkAdmission (key : OracleCircuit) : Bool :=
  (key.circuit.airs[213]?).any fun a => decide (a.interactions[302]? = some admissionGive)

/-! ## The complete check -/

def buses : List (Nat × List Member) :=
  [(67, [done]), (70, [member]), (71, [start, ctor]), (72, [group]), (107, [summary])]

def checkInventory (key : OracleCircuit) : Bool :=
  (buses.all fun (bus, members) => checkBus key bus members) &&
  (rows.all fun m => (key.circuit.airs[m.air]?).any (contains m)) &&
  checkChain key && checkPrivate key && checkAdmission key && Nested.Header.checkInventory key

end VLean.K.Family.Seal
