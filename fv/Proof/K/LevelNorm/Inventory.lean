import Proof.K.Arrays.Get

/-! Static requirements on the AIRs of the exported K circuit that provide
level normalization and the judgments it is defined with: the twenty members
of AIR 229 (`group-level-normal`) and the two LOffset AIRs 105 and 106.

Rust: `crates/vlean-circuit/src/rule/order.rs`, `Rule::level_order`,
`Rule::level_leaf`, `Rule::level_normal`, `Rule::level_list` and
`Rule::level_domination`, grouped by `crates/vlean-circuit/src/groups.rs` and
`crates/vlean-circuit/src/air/group.rs`, and
`crates/vlean-circuit/src/rule/simplify.rs`, `Rule::level_simplification`
for LOffset.

Columns 0 to 19 of the group are the member selectors in the order of
`groups.rs`, and column `112 + i` is the provider multiplicity of member
`i`. Every member lays its schema fields out from column 20 in alphabetical
order: a level takes its identifier and the six fields of its record, a
level array its identifier and five fields, and a natural its value and two
limbs. A standalone rule AIR has its selector in column 0 and its fields
from column 1. The lists below name only what the proofs read. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The grouped AIR of the level order and normal form. -/
def groupAir : Nat := 229

/-- A range-checked value: its two limbs are looked up under `gate`. -/
structure Split where
  gate : Swirl.Expr
  value : Swirl.Expr
  low : Nat
  high : Nat
  deriving DecidableEq

def Split.matches (s : Split) (a : Air) : Bool :=
  Range.splitMatches a s.gate s.value (c s.low) (c s.high)

/-- One rule: its selector, the judgment it provides, and the polynomials,
requests and range checks that the proofs use. Polynomials and requests are
listed exactly as they occur in the AIR. A rule is a member of the group
unless its AIR, multiplicity column and gate form are stated. -/
structure Member where
  selector : Nat
  bus : Nat
  message : List Swirl.Expr
  zeros : List Swirl.Expr
  reads : List Interaction
  splits : List Split
  air : Nat := groupAir
  mult : Nat := 112 + selector
  grouped : Bool := true

def Member.provider (m : Member) : Interaction :=
  ⟨m.bus, m.message, .neg (c m.mult), 0⟩

/-- The multiplicity of a provider is zero off its selected rows. `Group`
writes the gate as `(1 - s) * m`, a standalone rule AIR as `(1 + s * -1) * m`. -/
def Member.off (m : Member) : Swirl.Expr :=
  if m.grouped then .mul (.sub (k 1) (c m.selector)) (c m.mult)
  else .mul (.add (k 1) (.mul (c m.selector) (k (-1)))) (c m.mult)

/-- A polynomial of member `sel`, gated by its selector. -/
def on (sel : Nat) (e : Swirl.Expr) : Swirl.Expr := .mul (c sel) e

/-- A column of member `sel` equals an expression. -/
def eq (sel col : Nat) (rhs : Swirl.Expr) : Swirl.Expr := on sel (.sub (c col) rhs)

/-- A request of member `sel`. -/
def need (sel bus : Nat) (message : List Swirl.Expr) : Interaction :=
  ⟨bus, message, c sel, 1⟩

/-- The record of a level: its identifier at `start` and six stored fields. -/
def level (sel start : Nat) : Interaction :=
  need sel 4 ((List.range' start 7).map c)

/-- The record of a level array: its identifier at `start` and five stored fields. -/
def array (sel start : Nat) : Interaction :=
  need sel 6 ((List.range' start 6).map c)

/-- A natural at `col` with its limbs in the next two columns. -/
def natural (sel col : Nat) : Split := ⟨c sel, c col, col + 1, col + 2⟩

/-- `Spec::is_zero` on `kind - tag` with the indicator forced to zero
(`Rule::not_kind`): the inverse witness at `ind + 1` shows `kind ≠ tag`. -/
def notKind (sel kind : Nat) (tag : F) (ind : Nat) : List Swirl.Expr :=
  [on sel (.sub (.mul (.add (k (-tag)) (c kind)) (c (ind + 1)))
      (.add (k 1) (.mul (c ind) (k (-1))))),
    on sel (c ind)]

/-- `loffset-base`, AIR 105. Field a 1. `a` is not a successor. -/
def offsetBase : Member where
  air := 105
  selector := 0
  mult := 10
  grouped := false
  bus := 112
  message := [c 1, c 1, k 0]
  zeros := notKind 0 2 2 8
  reads := [level 0 1]
  splits := []

/-- `loffset-succ`, AIR 106. Fields a 1, b 8, k 15, sa 18. `sa` is the
successor of `a`. -/
def offsetSucc : Member where
  air := 106
  selector := 0
  mult := 25
  grouped := false
  bus := 112
  message := [c 18, c 8, .add (k 1) (c 15)]
  zeros := [eq 0 19 (k 2), eq 0 20 (c 1)]
  reads := [level 0 18, need 0 112 [c 1, c 8, c 15]]
  splits := [natural 0 15]

/-- `llt-offset`. Fields a 20, b 27, base 34, ka 41, kb 44. Columns 47 and
48 range-check `kb - ka - 1`. -/
def ltOffset : Member where
  selector := 0
  bus := 140
  message := [c 20, c 27]
  zeros := []
  reads := [need 0 112 [c 20, c 34, c 41], need 0 112 [c 27, c 34, c 44]]
  splits := [natural 0 41, natural 0 44,
    ⟨c 0, .add (.add (k (-1)) (.mul (c 41) (k (-1)))) (c 44), 47, 48⟩]

/-- `llt-zero`. Fields a 20, b 27, ka 34, kb 37, x 40, y 47. The base `x`
is `zero`, and columns 54 and 55 hold `Spec::is_zero` of the kind of `y`
with the indicator forced to zero. -/
def ltZero : Member where
  selector := 1
  bus := 140
  message := [c 20, c 27]
  zeros := [on 1 (c 41),
    on 1 (.sub (.mul (c 48) (c 55)) (.add (k 1) (.mul (c 54) (k (-1))))), on 1 (c 54)]
  reads := [level 1 40, level 1 47, need 1 112 [c 20, c 40, c 34],
    need 1 112 [c 27, c 47, c 37]]
  splits := []

/-- `llt-max`. The layout of `llt-zero`. The base `x` is a `max` and the
base `y` is a parameter or an `imax`. -/
def ltMax : Member where
  selector := 2
  bus := 140
  message := [c 20, c 27]
  zeros := [eq 2 41 (k 3), on 2 (.mul (.add (k (-4)) (c 48)) (.add (k (-1)) (c 48)))]
  reads := [level 2 40, level 2 47, need 2 112 [c 20, c 40, c 34],
    need 2 112 [c 27, c 47, c 37]]
  splits := []

/-- `llt-imax`. The layout of `llt-zero`. The base `x` is an `imax` and the
base `y` is a parameter. -/
def ltIMax : Member where
  selector := 3
  bus := 140
  message := [c 20, c 27]
  zeros := [eq 3 41 (k 4), eq 3 48 (k 1)]
  reads := [level 3 40, level 3 47, need 3 112 [c 20, c 40, c 34],
    need 3 112 [c 27, c 47, c 37]]
  splits := []

/-- `llt-param`. Fields a 20, b 27, i 34, j 37, ka 40, kb 43, x 46, y 53.
The bases are the parameters `i` and `j`, and columns 60 and 61 range-check
`j - i - 1`. -/
def ltParam : Member where
  selector := 4
  bus := 140
  message := [c 20, c 27]
  zeros := [eq 4 47 (k 1), eq 4 48 (c 34), eq 4 54 (k 1), eq 4 55 (c 37)]
  reads := [level 4 46, level 4 53, need 4 112 [c 20, c 46, c 40],
    need 4 112 [c 27, c 53, c 43]]
  splits := [natural 4 34, natural 4 37,
    ⟨c 4, .add (.add (k (-1)) (.mul (c 34) (k (-1)))) (c 37), 60, 61⟩]

/-- `llt-lhs`. Fields a 20, b 27, ka 34, kb 37, p 40, p' 47, q 54, q' 61,
x 68, y 75. The bases are both `max` or both `imax`, of `p q` and `p' q'`. -/
def ltLhs : Member where
  selector := 5
  bus := 140
  message := [c 20, c 27]
  zeros := [on 5 (.mul (.add (k (-3)) (c 69)) (.add (k (-4)) (c 69))),
    eq 5 70 (c 40), eq 5 71 (c 54), eq 5 76 (c 69), eq 5 77 (c 47), eq 5 78 (c 61)]
  reads := [level 5 68, level 5 75, need 5 112 [c 20, c 68, c 34],
    need 5 112 [c 27, c 75, c 37], need 5 140 [c 40, c 47]]
  splits := []

/-- `llt-rhs`. Fields a 20, b 27, ka 34, kb 37, p 40, q 47, q' 54, x 61,
y 68. The bases are both `max` or both `imax`, of `p q` and `p q'`. -/
def ltRhs : Member where
  selector := 6
  bus := 140
  message := [c 20, c 27]
  zeros := [on 6 (.mul (.add (k (-3)) (c 62)) (.add (k (-4)) (c 62))),
    eq 6 63 (c 40), eq 6 64 (c 47), eq 6 69 (c 62), eq 6 70 (c 40), eq 6 71 (c 54)]
  reads := [level 6 61, level 6 68, need 6 112 [c 20, c 61, c 34],
    need 6 112 [c 27, c 68, c 37], need 6 140 [c 47, c 54]]
  splits := []

/-- `lflat-leaf`. Field t 20. `t` is not a `max`. -/
def flatLeaf : Member where
  selector := 7
  bus := 141
  message := [c 20, c 20]
  zeros := notKind 7 21 3 27
  reads := [level 7 20]
  splits := []

/-- `lflat-l`. Fields a 20, b 27, m 34, t 41. `m` is `max a b`. -/
def flatL : Member where
  selector := 8
  bus := 141
  message := [c 34, c 41]
  zeros := [eq 8 35 (k 3), eq 8 36 (c 20), eq 8 37 (c 27)]
  reads := [level 8 34, need 8 141 [c 20, c 41]]
  splits := []

/-- `lflat-r`. The layout of `lflat-l`. -/
def flatR : Member where
  selector := 9
  bus := 141
  message := [c 34, c 41]
  zeros := [eq 9 35 (k 3), eq 9 36 (c 20), eq 9 37 (c 27)]
  reads := [level 9 34, need 9 141 [c 27, c 41]]
  splits := []

/-- `lnorm-atom`. Fields k 20, l 23, r 30. The base `r` of `l` is `zero`
or a parameter. -/
def normAtom : Member where
  selector := 10
  bus := 142
  message := [c 23, c 23]
  zeros := [on 10 (.mul (c 31) (.add (k (-1)) (c 31)))]
  reads := [level 10 30, need 10 112 [c 23, c 30, c 20]]
  splits := []

/-- `lnorm-imax`. Fields a 20, a' 27, b 34, b' 41, base 48, k 55, km 58,
l 61, m 68, n 75, r 82. The base `r` of `l` is `imax a b`. -/
def normIMax : Member where
  selector := 11
  bus := 142
  message := [c 61, c 75]
  zeros := [eq 11 83 (k 4), eq 11 84 (c 20), eq 11 85 (c 34)]
  reads := [level 11 82, need 11 112 [c 61, c 82, c 55],
    need 11 142 [c 20, c 27], need 11 142 [c 34, c 41],
    need 11 114 [c 27, c 41, c 68], need 11 112 [c 68, c 48, c 58],
    need 11 112 [c 75, c 48, .add (c 55) (c 58)]]
  splits := [natural 11 55, natural 11 58]

/-- `lnorm-max`. Fields args 20, first 26, k 33, l 36, maxoff 43, n 46,
r 53. The base `r` of `l` is a `max`. -/
def normMax : Member where
  selector := 12
  bus := 142
  message := [c 36, c 46]
  zeros := [eq 12 54 (k 3)]
  reads := [level 12 53, need 12 112 [c 36, c 53, c 33],
    need 12 144 [c 53, c 33, c 20, c 46, c 26, c 43], need 12 145 [c 53, c 20]]
  splits := []

/-- `lnorm-arg`. Fields nt 20, r 27, t 34, x 41. `r` is a `max`. -/
def normArg : Member where
  selector := 13
  bus := 143
  message := [c 27, c 41]
  zeros := [eq 13 28 (k 3)]
  reads := [level 13 27, need 13 141 [c 27, c 34], need 13 142 [c 34, c 20],
    need 13 141 [c 20, c 41]]
  splits := []

/-- `lnlist-one`. Fields args 20, base 26, k 33, kx 36, nil 39, out 45,
r 52, x 59. `args` is the snoc of the empty array `nil` and `x`. -/
def listOne : Member where
  selector := 14
  bus := 144
  message := [c 52, c 33, c 20, c 45, c 59, c 36]
  zeros := [on 14 (c 40), eq 14 21 (k 1), eq 14 22 (c 39), eq 14 23 (c 59)]
  reads := [array 14 20, array 14 39, need 14 143 [c 52, c 59],
    need 14 112 [c 59, c 26, c 36], need 14 112 [c 45, c 26, .add (c 33) (c 36)]]
  splits := [natural 14 33, natural 14 36]

/-- `lnlist-snoc`. Fields args 20, base 26, base_y 33, k 40, kx 43, ky 46,
m 49, maxoff 52, o 55, out 62, p 69, r 75, x 82, xs 89, y 96. `args` is the
snoc of the nonempty array `p` and `x`. Columns 103 to 106 hold `Spec::max`
of `kx` and `m`, columns 107 and 108 `Spec::is_zero` of the kind of `base`,
and column 109 the gate under which `m < kx` is range-checked. -/
def listSnoc : Member where
  selector := 15
  bus := 144
  message := [c 75, c 40, c 20, c 62, c 82, c 52]
  zeros := [eq 15 70 (k 1), eq 15 21 (k 1), eq 15 22 (c 69), eq 15 23 (c 82),
    on 15 (.mul (c 103) (.add (k (-1)) (c 103))),
    on 15 (.sub (.mul (c 103) (.add (c 43) (.mul (c 49) (k (-1))))) (c 104)),
    eq 15 52 (.add (c 49) (c 104)),
    on 15 (.sub (.mul (c 27) (c 108)) (.add (k 1) (.mul (c 107) (k (-1))))),
    eq 15 107 (c 109)]
  reads := [array 15 20, array 15 69, level 15 26, need 15 143 [c 75, c 82],
    need 15 112 [c 82, c 26, c 43],
    need 15 144 [c 75, c 40, c 69, c 55, c 96, c 49],
    need 15 112 [c 96, c 33, c 46], need 15 140 [c 26, c 33],
    need 15 112 [c 89, c 26, .add (c 40) (c 43)], need 15 113 [c 89, c 55, c 62]]
  splits := [natural 15 40, natural 15 43, natural 15 49,
    ⟨c 15, .add (.add (.mul (c 43) (k (-1))) (c 49)) (.mul (c 104) (k 2)), 105, 106⟩,
    ⟨.mul (c 15) (c 109), .add (.add (k (-1)) (c 43)) (.mul (c 49) (k (-1))), 110, 111⟩]

/-- `ldom-max`. Fields a 20, args 27, b 33, m 40. `m` is `max a b`. -/
def domMax : Member where
  selector := 16
  bus := 145
  message := [c 40, c 27]
  zeros := [eq 16 41 (k 3), eq 16 42 (c 20), eq 16 43 (c 33)]
  reads := [level 16 40, need 16 145 [c 20, c 27], need 16 145 [c 33, c 27]]
  splits := []

/-- `ldom-leaf`. Fields args 20, nt 26, t 33. `t` is not a `max`. -/
def domLeaf : Member where
  selector := 17
  bus := 145
  message := [c 33, c 20]
  zeros := notKind 17 34 3 40
  reads := [level 17 33, need 17 142 [c 33, c 26], need 17 146 [c 26, c 20]]
  splits := []

/-- `ldomn-max`. Fields a 20, args 27, b 33, m 40. `m` is `max a b`. -/
def domNMax : Member where
  selector := 18
  bus := 146
  message := [c 40, c 27]
  zeros := [eq 18 41 (k 3), eq 18 42 (c 20), eq 18 43 (c 33)]
  reads := [level 18 40, need 18 146 [c 20, c 27], need 18 146 [c 33, c 27]]
  splits := []

/-- `ldomn-leaf`. Fields a 20, args 27, base_a 33, base_x 40, i 47, ka 50,
kx 53, x 56. `a` is not a `max`. Columns 65 and 66 range-check `kx - ka`,
and columns 67 and 68 hold `Spec::is_zero` of the kind of `base_a`: off a
`zero` base the two bases are the same level. -/
def domNLeaf : Member where
  selector := 19
  bus := 146
  message := [c 20, c 27]
  zeros := notKind 19 21 3 63 ++ [on 19 (.mul (c 34) (c 67)),
    on 19 (.mul (.add (k 1) (.mul (c 67) (k (-1)))) (.add (.mul (c 33) (k (-1))) (c 40)))]
  reads := [level 19 20, level 19 33, need 19 9 [c 27, c 47, c 56],
    need 19 112 [c 20, c 33, c 50], need 19 112 [c 56, c 40, c 53]]
  splits := [natural 19 50, natural 19 53,
    ⟨c 19, .add (.mul (c 50) (k (-1))) (c 53), 65, 66⟩]

/-- The rules that provide LOffset, LLt, LFlat, LNorm, LArg, LNList, LDom
and LDomN. -/
def members : List Member :=
  [offsetBase, offsetSucc, ltOffset, ltZero, ltMax, ltIMax, ltParam, ltLhs, ltRhs,
    flatLeaf, flatL, flatR, normAtom, normIMax, normMax, normArg, listOne, listSnoc,
    domMax, domLeaf, domNMax, domNLeaf]

/-- The buses of LOffset, LLt, LFlat, LNorm, LArg, LNList, LDom and LDomN. -/
def buses : List Nat := [112, 140, 141, 142, 143, 144, 145, 146]

def Member.matches (m : Member) (a : Air) : Bool :=
  a.interactions.contains m.provider && a.zeros.contains m.off &&
  m.zeros.all a.zeros.contains && m.reads.all a.interactions.contains &&
  m.splits.all (·.matches a)

/-- Every interaction on the listed buses is a request with a bit count or
the provider of a listed rule on the AIR of that rule, and that AIR has the
rule's multiplicity gate, polynomials, requests and range checks. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    !buses.contains it.bus ||
      (if it.weight == 1 then Range.requestCountBit a.zeros it.count
       else members.any fun m => a.id == m.air && it == m.provider)) &&
  members.all fun m => (key.circuit.airs[m.air]?).any m.matches

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/- Controls on the same fixture. The check fails once a provider on one of
the listed buses is moved to another AIR or is given a different message,
once a rule loses its multiplicity gate, a constructor tag, a child link, a
premise request, a range limb or the inverse witness of a kind test, and
once another AIR gains a provider on the LNorm or the LOffset bus. -/
#guard Generated.candidateCircuit.any fun key =>
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (e : Swirl.Expr) : OracleCircuit :=
    edit groupAir fun a => { a with zeros := a.zeros.erase e }
  let dropRead (it : Interaction) : OracleCircuit :=
    edit groupAir fun a => { a with interactions := a.interactions.erase it }
  !checkInventory (edit groupAir fun a => { a with id := 228 }) &&
  !checkInventory (dropRead normIMax.provider) &&
  !checkInventory (dropZero normMax.off) &&
  !checkInventory (dropZero (eq 11 83 (k 4))) &&
  !checkInventory (dropZero (eq 11 85 (c 34))) &&
  !checkInventory (dropZero (eq 12 54 (k 3))) &&
  !checkInventory (dropZero (eq 15 70 (k 1))) &&
  !checkInventory (dropRead (need 11 142 [c 34, c 41])) &&
  !checkInventory (dropRead (need 12 145 [c 53, c 20])) &&
  !checkInventory (dropRead (need 13 141 [c 20, c 41])) &&
  !checkInventory (dropRead (need 17 146 [c 26, c 20])) &&
  !checkInventory (dropRead (need 15 124 [c 106])) &&
  !checkInventory (dropRead ⟨124, [c 111], .mul (c 15) (c 109), 1⟩) &&
  !checkInventory (dropZero (on 17 (.sub (.mul (.add (k (-3)) (c 34)) (c 41))
    (.add (k 1) (.mul (c 40) (k (-1))))))) &&
  !checkInventory (edit 176 fun a =>
    { a with interactions := a.interactions ++ [⟨142, [c 29, c 19], .neg (c 49), 0⟩] }) &&
  !checkInventory (dropZero ltLhs.off) &&
  !checkInventory (dropZero (eq 5 76 (c 69))) &&
  !checkInventory (dropZero (eq 6 70 (c 40))) &&
  !checkInventory (dropZero (on 1 (c 54))) &&
  !checkInventory (dropRead (need 0 124 [c 48])) &&
  !checkInventory (dropRead (need 8 141 [c 20, c 41])) &&
  !checkInventory (dropZero (on 7 (c 27))) &&
  !checkInventory (dropRead (need 19 9 [c 27, c 47, c 56])) &&
  !checkInventory (dropZero (on 19 (.mul (c 34) (c 67)))) &&
  !checkInventory (dropRead (need 19 0 [c 65])) &&
  !checkInventory (edit 106 fun a => { a with zeros := a.zeros.erase (eq 0 19 (k 2)) }) &&
  !checkInventory (edit 106 fun a => { a with zeros := a.zeros.erase offsetSucc.off }) &&
  !checkInventory (edit 105 fun a => { a with zeros := a.zeros.erase (on 0 (c 8)) }) &&
  !checkInventory (edit 106 fun a => { a with id := 105 }) &&
  !checkInventory (edit 176 fun a =>
    { a with interactions := a.interactions ++ [⟨112, [c 29, c 19, c 20], .neg (c 49), 0⟩] })

theorem Member.off_mem {m : Member} {a : Air} (ok : m.matches a = true) : m.off ∈ a.zeros := by
  simp only [Member.matches, Bool.and_eq_true] at ok
  exact List.contains_iff_mem.mp ok.1.1.1.2

theorem Member.zero_mem {m : Member} {a : Air} {e : Swirl.Expr}
    (ok : m.matches a = true) (required : e ∈ m.zeros) : e ∈ a.zeros := by
  simp only [Member.matches, Bool.and_eq_true] at ok
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.1.2 e required)

theorem Member.read_mem {m : Member} {a : Air} {it : Interaction}
    (ok : m.matches a = true) (required : it ∈ m.reads) : it ∈ a.interactions := by
  simp only [Member.matches, Bool.and_eq_true] at ok
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.2 it required)

theorem Member.split_mem {m : Member} {a : Air} {s : Split}
    (ok : m.matches a = true) (required : s ∈ m.splits) : s.matches a = true := by
  simp only [Member.matches, Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2 s required

/-- The AIR of a listed rule in a checked key has what the rule lists. -/
theorem matches_at {key : OracleCircuit} {m : Member} {a : Air}
    (checked : checkInventory key = true) (listed : m ∈ members)
    (airAt : key.circuit.airs[m.air]? = some a) : m.matches a = true := by
  have present := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m listed
  simpa only [airAt, Option.any_some] using present

/-- An interaction on one of the listed buses is a request whose count is a
bit, or the provider of a listed rule on the AIR of that rule. -/
theorem classify {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (registered : it ∈ a.interactions) (bus : buses.contains it.bus = true) :
    Range.requestCountBit a.zeros it.count = true ∨
      ∃ m ∈ members, a.id = m.air ∧ it = m.provider := by
  have inv := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem) it registered
  simp only [bus, Bool.not_true, Bool.false_or] at inv
  split at inv
  · exact .inl inv
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at inv
    exact .inr inv

/-- A nonzero multiplicity selects the rule. -/
theorem Member.selected {m : Member} {params : Array F} {r : Frame}
    (off : total params r m.off = 0) (nonzero : cell r.cur m.mult ≠ 0) :
    cell r.cur m.selector = 1 := by
  unfold Member.off at off
  split at off
  · simp only [total] at off
    have h := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero
    grind
  · simp only [total] at off
    have h := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero
    grind

/-- A listed rule is among the rules of its bus. -/
theorem on_bus {m : Member} (listed : m ∈ members) {bus : Nat} (eq : m.bus = bus) :
    m ∈ members.filter (fun other => other.bus == bus) :=
  List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩

end VLean.K.LevelNorm
