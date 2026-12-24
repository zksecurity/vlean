import Proof.K.Nested.Tele.Inventory

/-! Provider layouts of the comparison rules in
`crates/vlean-circuit/src/rule/nested_public/compare.rs`
(`docs/nested-public/compare.md`): buses 263 to 269, `NpCmp`, `NpTele`,
`NpScalar`, `NpLS`, `NpCmpAt`, `NpStream` and `NpLamTele`. The 21 members
and their columns are those of the exported candidate circuit: eighteen in
AIR 243, two in AIR 252 (`NpLS` reflexivity and `NpCmpAt`) and
one in AIR 253 (`NpCmp` from `NpScalar`), with the two directions of a
scalar rule sharing one column layout. The lists name what the proofs
read. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl
open LevelNorm (Member Split on eq need natural level array)
open Apps (exprRecord arrayRecord)
open Judgment.Normal (childDifference tagTests)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `infer::bundle`: `ps` is a bit, `b ≤ 2` when it is 0 and `3 ≤ b ≤ 4`
when it is 1. `low` and `high` are the two gates. -/
def bundleZeros (sel ps low high : Nat) : List Swirl.Expr :=
  [on sel (.mul (c ps) (.add (k (-1)) (c ps))),
    on sel (.sub (.add (k 1) (.mul (c ps) (k (-1)))) (c low)),
    on sel (.sub (c ps) (c high))]

def bundleSplits (sel b low high lo : Nat) : List Split :=
  [natural sel b,
    ⟨.mul (c sel) (c low), .add (k 2) (.mul (c b) (k (-1))), lo, lo+1⟩,
    ⟨.mul (c sel) (c high), .add (k (-3)) (c b), lo+2, lo+3⟩,
    ⟨.mul (c sel) (c high), .add (k 4) (.mul (c b) (k (-1))), lo+4, lo+5⟩]

/-- The stage `b - ps` as it appears in a request. -/
def stage (b ps : Nat) : Swirl.Expr := .add (c b) (.mul (c ps) (k (-1)))

/-- `child < parent`, with the limbs of the difference at `lo`. -/
def below (sel parent child lo : Nat) : Split := ⟨c sel, childDifference parent child, lo, lo+1⟩

/-- `0 < n`, as the range check of `n - 1`. -/
def positive (sel n lo : Nat) : Split := ⟨c sel, .add (k (-1)) (c n), lo, lo+1⟩

/-- `n ≤ 4096`. -/
def limited (sel n lo : Nat) : Split := ⟨c sel, .add (k 4096) (.mul (c n) (k (-1))), lo, lo+1⟩

/-- `lvl ≤ b - ps`, in the two column orders of the exporter. -/
def early (sel b ps lvl lo : Nat) : Split :=
  ⟨c sel, .add (.add (c b) (.mul (c lvl) (k (-1)))) (.mul (c ps) (k (-1))), lo, lo+1⟩
def earlyAlias (sel b ps lvl lo : Nat) : Split :=
  ⟨c sel, .add (.add (.mul (c lvl) (k (-1))) (c b)) (.mul (c ps) (k (-1))), lo, lo+1⟩

/-- A node at `start` of kind `tag` with one or two children. -/
def unary (sel start : Nat) (tag : F) (x : Swirl.Expr) : List Swirl.Expr :=
  [eq sel (start+1) (k tag), eq sel (start+2) x]
def binary (sel start : Nat) (tag : F) (x y : Nat) : List Swirl.Expr :=
  [eq sel (start+1) (k tag), eq sel (start+2) (c x), eq sel (start+3) (c y)]

/-- `[head]` at `single`, with the empty array at `nil`. -/
def singleton (sel nil single head : Nat) : List Swirl.Expr :=
  on sel (c (nil+1)) :: binary sel single 1 nil head

/-- The two nodes with kinds at `x` and `y` are not both of kind `tag`. The
indicators and inverses occupy the columns from `lo`, their product the last. -/
def notBoth (sel : Nat) (tag : F) (x y lo : Nat) : List Swirl.Expr :=
  tagTests sel (.add (k (-tag)) (c x)) lo (lo+1) ++
    tagTests sel (.add (k (-tag)) (c y)) (lo+2) (lo+3) ++
    [on sel (.sub (.mul (c lo) (c (lo+2))) (c (lo+4))), on sel (c (lo+4))]

private def member (air selector mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List Split) : Member :=
  { air, selector, mult, bus, message, zeros, reads, splits }

/-! ### `NpCmp` and `NpTele` -/

def cmpScalar := member 253 16 199 263 [c 25, c 35, c 22, c 41, c 38, c 32, c 47, c 56] []
  [need 16 265 [c 25, c 35, c 22, c 44, c 47, c 56]] []

def cmpPi := member 243 38 372 263 [c 77, c 105, c 74, c 111, c 108, c 102, c 124, c 133]
  (binary 38 124 6 56 84 ++ binary 38 133 6 65 93 ++ [on 38 (c 118)])
  [exprRecord 38 124, exprRecord 38 133, arrayRecord 38 117,
    need 38 264 [c 77, c 105, c 74, c 114, .add (k (-1)) (c 108), c 102, c 117, c 56, c 84, c 65, c 93]]
  [natural 38 108, natural 38 111, natural 38 114, positive 38 108 142, below 38 111 114 144]

def teleNext := member 243 39 373 264
  [c 77, c 105, c 74, c 134, c 108, c 102, c 120, c 56, c 193, c 65, c 202]
  (binary 39 193 6 175 84 ++ binary 39 202 6 184 93 ++ binary 39 111 1 102 166 ++
    singleton 39 152 159 111)
  [exprRecord 39 193, exprRecord 39 202, exprRecord 39 111, arrayRecord 39 152, arrayRecord 39 159,
    need 39 166 [c 56, c 120, k 0, c 143], need 39 166 [c 65, c 120, k 0, c 166],
    need 39 60 [c 159, c 120, c 127],
    need 39 263 [c 77, c 105, c 74, c 137, c 108, c 102, c 143, c 166],
    need 39 264 [c 77, c 105, c 74, c 140, .add (k (-1)) (c 108), .add (k 1) (c 102), c 127,
      c 175, c 84, c 184, c 93]]
  [natural 39 102, natural 39 108, natural 39 134, natural 39 137, natural 39 140,
    positive 39 108 211, below 39 134 140 213, below 39 134 137 215]

def teleLast := member 243 40 374 264
  [c 77, c 87, c 74, c 116, c 90, c 84, c 102, c 56, c 175, c 65, c 184]
  (binary 40 93 1 84 148 ++ singleton 40 134 141 93 ++ notBoth 40 6 176 185 197)
  [exprRecord 40 93, exprRecord 40 175, exprRecord 40 184, arrayRecord 40 134, arrayRecord 40 141,
    need 40 166 [c 56, c 102, k 0, c 125], need 40 166 [c 65, c 102, k 0, c 148],
    need 40 60 [c 141, c 102, c 109],
    need 40 263 [c 77, c 87, c 74, c 122, c 90, c 84, c 125, c 148],
    need 40 166 [c 175, c 109, k 0, c 157], need 40 166 [c 184, c 109, k 0, c 166],
    need 40 263 [c 77, c 87, c 74, c 119, c 90, .add (k 1) (c 84), c 157, c 166]]
  [natural 40 84, natural 40 116, natural 40 119, natural 40 122,
    below 40 116 119 193, below 40 116 122 195]

/-! ### `NpScalar`. `rev` exchanges the two compared terms. -/

def pair (rev : Bool) (x y : Nat) : List Swirl.Expr := if rev then [c y, c x] else [c x, c y]

def scalarLevels := member 243 41 375 265 [c 59, c 66, c 56, c 69, c 72, c 81] []
  [need 41 266 [c 72, c 81]] []

/-- The stored wrapper and its application, from the first columns `value`
(the record of `second`) and `head` (the application) of its two blocks. -/
def wrapper (rev : Bool) : Member :=
  let sel := if rev then 43 else 42
  member 243 sel (if rev then 377 else 376) 265 ([c 86, c 135, c 65, c 138] ++ pair rev 230 261)
    (bundleZeros sel 193 270 271 ++ binary sel 261 4 175 252 ++ binary sel 175 4 141 230 ++
      binary sel 141 3 93 239 ++ binary sel 239 1 169 159 ++ [on sel (c 170)] ++
      binary sel 126 5 212 150 ++ unary sel 212 2 (c 196) ++ [eq sel 197 (k 1), on sel (c 198)] ++
      binary sel 150 5 203 68 ++ [on sel (c 69), eq sel 70 (k 1)] ++
      binary sel 117 6 56 184 ++ binary sel 184 6 77 221 ++ unary sel 221 2 (c 245))
    [exprRecord sel 261, exprRecord sel 175, exprRecord sel 141, array sel 239, array sel 169,
      exprRecord sel 126, exprRecord sel 212, level sel 196, exprRecord sel 150, exprRecord sel 68,
      exprRecord sel 117, exprRecord sel 184, exprRecord sel 221,
      need sel 243 [c 86, c 135, c 166, c 93, k 1, c 117, c 126],
      need sel 258 [c 86, c 135, stage 65 193, c 193, c 230]]
    (bundleSplits sel 65 270 271 272 ++ [natural sel 166, early sel 65 193 166 278])

def wrapperAlias (rev : Bool) : Member :=
  let sel := if rev then 45 else 44
  member 243 sel (if rev then 379 else 378) 265 ([c 129, c 187, c 108, c 190] ++ pair rev 282 313)
    (bundleZeros sel 245 322 323 ++ binary sel 313 4 227 304 ++ binary sel 227 4 193 282 ++
      binary sel 193 3 145 291 ++ binary sel 291 1 221 211 ++ [on sel (c 222)] ++
      binary sel 178 5 264 202 ++ unary sel 264 2 (c 248) ++ [eq sel 249 (k 1), on sel (c 250)] ++
      binary sel 202 5 255 111 ++ [on sel (c 112), eq sel 113 (k 1)] ++
      binary sel 169 6 56 236 ++ binary sel 236 6 120 273 ++ unary sel 273 2 (c 297) ++
      binary sel 282 3 65 221 ++ unary sel 99 2 (c 92))
    [exprRecord sel 313, exprRecord sel 227, exprRecord sel 193, array sel 291, array sel 221,
      exprRecord sel 178, exprRecord sel 264, level sel 248, exprRecord sel 202, exprRecord sel 111,
      exprRecord sel 169, exprRecord sel 236, exprRecord sel 273, exprRecord sel 282, exprRecord sel 99,
      need sel 243 [c 129, c 187, c 218, c 145, k 1, c 169, c 178],
      need sel 243 [c 129, c 187, c 89, c 65, k 0, c 99, c 136],
      need sel 258 [c 129, c 187, stage 108 245, c 245, c 136]]
    (bundleSplits sel 108 322 323 324 ++ [natural sel 218, natural sel 89,
      early sel 108 245 218 330, earlyAlias sel 108 245 89 332])

def aliased (rev : Bool) : Member :=
  let sel := if rev then 47 else 46
  member 243 sel (if rev then 381 else 380) 265 ([c 59, c 108, c 56, c 111] ++ pair rev 90 126)
    (bundleZeros sel 123 142 143 ++ binary sel 90 3 66 117 ++ [on sel (c 118)] ++
      unary sel 99 2 (c 135))
    [exprRecord sel 90, array sel 117, exprRecord sel 99,
      need sel 243 [c 59, c 108, c 114, c 66, k 0, c 99, c 126],
      need sel 258 [c 59, c 108, stage 56 123, c 123, c 126]]
    (bundleSplits sel 56 142 143 144 ++ [natural sel 114, early sel 56 123 114 150])

def head (right : Bool) : Member :=
  let sel := if right then 49 else 48
  member 243 sel (if right then 383 else 382) 265 [c 59, c 66, c 56, c 69, c 90, c 99]
    (bundleZeros sel 78 108 109)
    ([need sel 258 [c 59, c 66, stage 56 78, c 78, c 81],
      need sel 255 [c 72, c 90, c 81], need sel 255 [c 75, c 99, c 81]] ++
      if right then [need sel 261 [c 59, c 66, c 56, c 90, k 0], need sel 261 [c 59, c 66, c 56, c 99, k 1]]
      else [need sel 261 [c 59, c 66, c 56, c 90, k 1]])
    (bundleSplits sel 56 108 109 110)

/-! ### `NpLS` -/

def lsRefl := member 252 13 185 266 [c 17, c 17] [] [] []

def lsSort := member 243 50 384 266 [c 70, c 79] (unary 50 70 2 (c 56) ++ unary 50 79 2 (c 63))
  [exprRecord 50 70, exprRecord 50 79, need 50 214 [c 56, c 63, k 2]] []

def lsPi := member 243 51 385 266 [c 92, c 101] (binary 51 92 6 56 74 ++ binary 51 101 6 65 83)
  [exprRecord 51 92, exprRecord 51 101, need 51 266 [c 56, c 65], need 51 266 [c 74, c 83]] []

/-! ### `NpCmpAt`, `NpStream` and `NpLamTele` -/

def cmpAt := member 252 14 186 267 [c 20, c 30, c 17, c 27, c 39, c 48] []
  [need 14 263 [c 20, c 30, c 17, c 36, c 33, c 27, c 39, c 48]]
  [natural 14 33, limited 14 33 57]

def streamCmp := member 243 52 386 268 [c 59, c 69, c 56, c 72, c 66, c 75, c 84] []
  [need 52 267 [c 59, c 69, c 56, c 66, c 75, c 84]] []

def streamLam := member 243 53 387 268 [c 59, c 69, c 56, c 72, c 66, c 106, c 124]
  (binary 53 106 5 88 115 ++ binary 53 124 5 97 133 ++ [on 53 (c 82)])
  [exprRecord 53 106, exprRecord 53 124, arrayRecord 53 81,
    need 53 269 [c 59, c 69, c 56, c 75, c 78, c 66, c 81, c 88, c 115, c 97, c 133]]
  [natural 53 72, natural 53 75, natural 53 78, below 53 72 75 142, limited 53 78 144]

def lamPeel := member 243 54 388 269
  [c 77, c 105, c 74, c 131, c 146, c 102, c 117, c 172, c 190, c 181, c 199]
  (binary 54 190 5 56 84 ++ binary 54 199 5 65 93 ++ binary 54 108 1 102 163 ++
    singleton 54 149 156 108)
  [exprRecord 54 190, exprRecord 54 199, exprRecord 54 108, arrayRecord 54 149, arrayRecord 54 156,
    need 54 166 [c 172, c 117, k 0, c 137], need 54 166 [c 181, c 117, k 0, c 163],
    need 54 60 [c 156, c 117, c 124], need 54 267 [c 77, c 105, c 74, c 102, c 137, c 163],
    need 54 269 [c 77, c 105, c 74, c 134, .add (k (-1)) (c 146), .add (k 1) (c 102), c 124,
      c 56, c 84, c 65, c 93]]
  [natural 54 102, natural 54 131, natural 54 134, natural 54 146,
    positive 54 146 208, below 54 131 134 210]

def lamStop := member 243 55 389 269
  [c 59, c 78, c 56, c 104, k 0, c 75, c 90, c 142, c 169, c 151, c 178]
  (binary 55 81 1 75 133 ++ singleton 55 119 126 81 ++ notBoth 55 5 170 179 189)
  [exprRecord 55 81, exprRecord 55 169, exprRecord 55 178, arrayRecord 55 119, arrayRecord 55 126,
    need 55 166 [c 142, c 90, k 0, c 110], need 55 166 [c 151, c 90, k 0, c 133],
    need 55 60 [c 126, c 90, c 97], need 55 267 [c 59, c 78, c 56, c 75, c 110, c 133],
    need 55 166 [c 169, c 97, k 0, c 66], need 55 166 [c 178, c 97, k 0, c 66],
    need 55 253 [c 59, c 78, c 56, c 107, .add (k 1) (c 75), c 66, c 160]]
  [natural 55 75, natural 55 104, natural 55 107, below 55 104 107 187]

/-! ### The seven buses -/

def cmpMembers : List Member := [cmpScalar, cmpPi]
def teleMembers : List Member := [teleNext, teleLast]
def scalarMembers : List Member :=
  [scalarLevels, wrapper false, wrapper true, wrapperAlias false, wrapperAlias true,
    aliased false, aliased true, head false, head true]
def lsMembers : List Member := [lsRefl, lsSort, lsPi]
def streamMembers : List Member := [streamCmp, streamLam]
def lamMembers : List Member := [lamPeel, lamStop]

/-- Each bus of the family with all the providers it may have. -/
def buses : List (Nat × List Member) :=
  [(263, cmpMembers), (264, teleMembers), (265, scalarMembers), (266, lsMembers), (267, [cmpAt]),
    (268, streamMembers), (269, lamMembers)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rules) => Judgment.Normal.checkBus key bus rules

end VLean.K.Nested.Compare
