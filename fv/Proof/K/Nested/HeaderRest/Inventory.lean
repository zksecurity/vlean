import Proof.K.Nested.Header.Inventory

/-! The rows of the header tables 4 to 13 and of the generator header.

`crates/vlean-circuit/src/rule/nested_public/header.rs` builds the rows. The
tables are 4 (prefix slots), 5 (induction hypotheses of a slot), 6 (classes),
7 (constructors of a class), 8 (generated constructors of a class), 9 (field
kinds of a generated constructor), 10 (auxiliaries), 11 (projection tables),
12 (bodies of a table) and 13 (rules of an auxiliary). The rows are in
production AIR 242, except the kind row, which is in AIR 254. A token of
table 9 has two parent indices, and the tokens of tables 4 and 6 carry
running sums. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record)
open Header (hdr member scalars splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The rows -/

/-- `np-header-hdr` as the provider of `NpGenHdr`: `block, first, pre, pvars`.
Both arrays have `nP + nSlots` entries and `pvars` starts with `params`. The
list includes the level tests behind the column `isProp` (96). -/
def genHdr : Member :=
  { hdr with
    mult := 550, bus := 224, message := [c 56, c 80, c 153, c 160]
    zeros := [eq 0 157 (c 121 +ₑ c 130), eq 0 164 (c 121 +ₑ c 130), eq 0 143 (c 121), eq 0 94 (c 136),
      eq 0 193 (c 136), eq 0 174 (c 102 +ₑ c 136), on 0 (c 210),
      on 0 ((k (-2) +ₑ c 77) *ₑ c 220),
      on 0 (((k (-2) +ₑ c 77) *ₑ c 221) -ₑ (k 1 +ₑ (c 220 *ₑ k (-1)))), eq 0 96 (c 220),
      eq 0 71 (c 102), on 0 (c 72)]
    reads := [record 0 5 153 7, record 0 5 160 7, record 0 5 139 7, record 0 6 90 6, record 0 6 189 6,
      record 0 6 170 6, record 0 4 195 7, record 0 4 209 7, record 0 4 70 7,
      need 0 197 [c 160, c 121, c 139],
      need 0 48 [c 90, k 0], need 0 48 [c 189, c 102], need 0 48 [c 170, k 0], need 0 214 [c 195, c 209, c 77]]
    splits := [natural 0 115, natural 0 118, natural 0 130, natural 0 133, natural 0 121, natural 0 136,
      natural 0 102] }

/-- `np-header-slot-motive`: `s` 195, `a1` 56, `a2` 59, `ind` 106, `lvls`
139, `ds` 96, `cls` 69, `ctor` 72 and the slot variable 205. -/
def slotMotive : Member :=
  member 8 557 230 [c 62, c 103, c 195, k 1, c 106, c 139, c 96, c 69, c 72, k 0]
    [eq 8 69 (c 56), eq 8 72 (c 106), eq 8 206 (k 1), eq 8 207 (c 154 +ₑ c 195), eq 8 208 (c 221),
      eq 8 222 (k 2), eq 8 223 (c 214), on 8 (c 215)]
    [scalars 8 [62, 103, 186, 169, 154, 136, 133, 157, 145, 163, 148, 151, 160, 166, 189, 198, 130, 192],
      record 8 5 62 7, record 8 7 72 24, record 8 5 96 7, record 8 7 106 24, record 8 6 139 6,
      record 8 3 205 9, record 8 4 214 7, record 8 3 221 9, need 8 224 [c 62, c 103, c 172, c 179],
      need 8 8 [c 179, c 154 +ₑ c 195, c 205]]
    [natural 8 56, natural 8 59, natural 8 69, natural 8 154, natural 8 195]

/-- `np-header-slot-minor`: `s` 198, `a1` 56, `a2` 59, `ind` 106, `lvls`
139, `ds` 96, `cls` 69, `ctor` 72, `nIhs` 151 and the slot variable 208. -/
def slotMinor : Member :=
  member 9 558 230 [c 62, c 103, c 198, k 0, c 106, c 139, c 96, c 69, c 72, c 151]
    [eq 9 106 (c 72), on 9 (c 143), on 9 (c 100), eq 9 209 (k 1), eq 9 210 (c 157 +ₑ c 198),
      eq 9 211 (c 224), eq 9 225 (k 2), eq 9 226 (c 217), on 9 (c 218)]
    [scalars 9 [62, 103, 189, 172, 157, 136, 133, 160, 145, 166, 148, 154, 163, 169, 192, 201, 130, 195],
      record 9 5 62 7, record 9 7 72 24, record 9 5 96 7, record 9 7 106 24, record 9 6 139 6,
      record 9 3 208 9, record 9 4 217 7, record 9 3 224 9, need 9 224 [c 62, c 103, c 175, c 182],
      need 9 8 [c 182, c 157 +ₑ c 198, c 208]]
    [natural 9 56, natural 9 59, natural 9 69, natural 9 151, natural 9 157, natural 9 198]

/-- `np-header-ih`: `s` 75, `l` 72, `field` 66, `cls` 63. -/
def ih : Member :=
  member 10 559 231 [c 56, c 69, c 75, c 72, c 66, c 63] [] []
    [natural 10 63, natural 10 66, natural 10 72, natural 10 75]

/-- `np-header-cls`: `c` 66, `a1` 56, `ind` 88, `lvls` 121, `ds` 69, `nPc`
148, `nIdx` 139, `member` 127, `nCtors` 136, `formerTy` 79. -/
def cls : Member :=
  member 11 560 232 [c 59, c 76, c 66, c 88, c 121, c 69, c 148, c 139, c 127, c 136, c 79] []
    [scalars 11 [59, 76, 166, 163, 145, 118, 115, 151, 130, 157, 133, 142, 154, 160, 169, 175, 112, 172],
      record 11 5 69 7, record 11 3 79 9, record 11 7 88 24, record 11 6 121 6]
    [natural 11 56, natural 11 66, natural 11 115, natural 11 127, natural 11 136, natural 11 139,
      natural 11 148, splitAt 11 (c 115 +ₑ (c 127 *ₑ k (-1))) 182]

/-- `np-header-clsctor`: `c` 63, `j` 69, `slot` 75, `nF` 72. -/
def clsCtor : Member :=
  member 12 561 233 [c 56, c 66, c 63, c 69, c 75, c 72] [] [record 12 7 75 24]
    [natural 12 63, natural 12 69, natural 12 72]

/-- `np-header-genctor`: `c` 63, `j` 69, `slot` 78, `nF` 72, `tyD` 102,
`tyN` 111, `s` 75. -/
def genCtor : Member :=
  member 13 562 234 [c 56, c 66, c 63, c 69, c 78, c 72, c 102, c 111, c 75] []
    [need 13 233 [c 56, c 66, c 63, c 69, c 78, c 72], record 13 7 78 24, record 13 3 102 9,
      record 13 3 111 9]
    [natural 13 63, natural 13 69, natural 13 72, natural 13 75]

/-- `np-header-kind` in AIR 254: `c` 34, `j` 46, `i` 43, `code` 37, `t` 49,
`tele` 52. -/
def kind : Member :=
  { air := 254, selector := 1, mult := 131, bus := 235, zeros := [], reads := []
    message := [c 27, c 40, c 34, c 46, c 43, c 37, c 49, c 52]
    splits := [natural 1 34, natural 1 37, natural 1 43, natural 1 46, natural 1 49, natural 1 52] }

/-- `np-header-tbl`: `t` 96, `member` 90, `ctor` 63, `nFields` 93. -/
def tbl : Member :=
  member 14 563 236 [c 56, c 87, c 96, c 90, c 63, c 93] [] [record 14 7 63 24]
    [natural 14 90, natural 14 93, natural 14 96]

/-- `np-header-tblbody`: `t` 78, `i` 75, `body` 63. -/
def tblBody : Member :=
  member 15 564 237 [c 56, c 72, c 78, c 75, c 63] [] [record 15 3 63 9]
    [natural 15 75, natural 15 78]

/-- `np-header-aux` as the provider of `NpAux`: `a` 56, `m` 136, `gNP` 103,
`gNctors` 97. The recursor entry `k + a` has type 245 and 178 rules, and
column 143 is the rank of the slot `m`. -/
def aux : Member :=
  member 16 565 238 [c 66, c 94, c 56, c 136, c 103, c 97]
    [eq 16 234 (k 6), eq 16 235 (c 85), eq 16 236 (c 73), eq 16 119 (k 3), eq 16 120 (c 136),
      eq 16 121 (c 254), eq 16 178 (c 97), eq 16 260 (c 94)]
    [scalars 16 [66, 94, 193, 190, 172, 133, 130, 175, 160, 184, 163, 169, 181, 187, 196, 226, 127, 199],
      need 16 228 [c 66, c 94, c 56 +ₑ c 130, c 202, c 166, c 242, c 178, c 245, c 82, c 109],
      need 16 105 [c 245, c 166 +ₑ c 196, c 233], need 16 15 [c 85, c 118, c 59],
      need 16 84 [c 136, c 103, c 100, c 97, c 106, c 267], need 16 46 [c 136, c 66, k 0],
      record 16 3 233 9, record 16 3 118 9, record 16 7 136 24]
    [natural 16 56, natural 16 94, natural 16 97, natural 16 103, natural 16 130, natural 16 178,
      splitAt 16 ((k (-1) +ₑ c 94) +ₑ (c 143 *ₑ k (-1))) 265,
      splitAt 16 ((k (-1) +ₑ c 260) +ₑ (c 267 *ₑ k (-1))) 268]

/-- The same row as the provider of `NpAuxRule` at rule 0. -/
def auxStart : Member := { aux with mult := 566, bus := 239, message := [c 66, c 94, c 56, k 0] }

/-- `np-header-auxrule`: `a` 56, `j` 111, `ctor` 66, `nf` 150, `m` 120,
`gNP` 105, `gNctors` 102. -/
def auxRule : Member :=
  member 17 567 239 [c 59, c 90, c 56, k 1 +ₑ c 111] [eq 17 199 (c 90)]
    [scalars 17 [59, 90, 174, 171, 156, 117, 114, 159, 144, 165, 147, 153, 162, 168, 177, 192, 108, 180],
      need 17 238 [c 59, c 90, c 56, c 120, c 105, c 102], need 17 239 [c 59, c 90, c 56, c 111],
      need 17 229 [c 59, c 90, c 56 +ₑ c 114, c 111, c 66, c 150, c 183, c 93],
      need 17 86 [c 66, c 120, c 111], need 17 85 [c 66, c 105, c 150, c 204]]
    [natural 17 56, natural 17 111, natural 17 114, natural 17 150, natural 17 90,
      splitAt 17 ((k (-1) +ₑ c 199) +ₑ (c 204 *ₑ k (-1))) 205]

/-- The close row with the counts of the remaining top-level tables. -/
def close : Member :=
  { Header.close with splits := [natural 1 75, natural 1 78, natural 1 81, natural 1 93, natural 1 96] }

def rows : List Member :=
  [genHdr, close, slotMotive, slotMinor, ih, cls, clsCtor, genCtor, kind, tbl, tblBody, aux, auxStart, auxRule]

/-! ## The chain tokens -/

/-- An entry row of a table. It requests the token of its own index at
register `take` and provides the next one at register `give`. The sums
before and after the entry are `a1, a2` and `b1, b2`. -/
structure Entry where
  air : Nat
  selector : Nat
  block : Nat
  first : Nat
  tab : F
  p1 : Swirl.Expr
  p2 : Swirl.Expr
  index : Nat
  a1 : Swirl.Expr
  a2 : Swirl.Expr
  b1 : Swirl.Expr
  b2 : Swirl.Expr
  take : Nat
  give : Nat
  deriving DecidableEq

def Entry.token (e : Entry) (i s1 s2 : Swirl.Expr) : List Swirl.Expr :=
  [c e.block, c e.first, k e.tab, e.p1, e.p2, i, s1, s2]

/-- A table that an entry row starts at register `start` and closes at
register `stop` with `count` entries. The parent indices are `(index, 0)`,
or `(p1, index)` for the table with two parent indices (`deep`). -/
structure Child where
  entry : Entry
  tab : F
  deep : Bool
  count : Swirl.Expr
  start : Nat
  stop : Nat
  deriving DecidableEq

def Child.p1 (x : Child) : Swirl.Expr := if x.deep then x.entry.p1 else c x.entry.index
def Child.p2 (x : Child) : Swirl.Expr := if x.deep then c x.entry.index else k 0

def Child.token (x : Child) (i : Swirl.Expr) : List Swirl.Expr :=
  [c x.entry.block, c x.entry.first, k x.tab, x.p1, x.p2, i, k 0, k 0]

/-- A table that the header row starts and the close row ends at the count
and the sums of its columns. -/
structure Root where
  tab : F
  start : Nat
  count : Nat
  s1 : Swirl.Expr
  s2 : Swirl.Expr
  stop : Nat
  deriving DecidableEq

def slotMotiveEntry : Entry :=
  ⟨242, 8, 62, 103, 4, k 0, k 0, 195, c 56, c 59, k 1 +ₑ c 56, c 59, 563, 564⟩
def slotMinorEntry : Entry :=
  ⟨242, 9, 62, 103, 4, k 0, k 0, 198, c 56, c 59, c 56, k 1 +ₑ c 59, 624, 625⟩
def ihEntry : Entry := ⟨242, 10, 56, 69, 5, c 75, k 0, 72, k 0, k 0, k 0, k 0, 641, 642⟩
def clsEntry : Entry :=
  ⟨242, 11, 59, 76, 6, k 0, k 0, 66, c 56, k 0, c 56 +ₑ c 136, k 0, 695, 696⟩
def clsCtorEntry : Entry := ⟨242, 12, 56, 66, 7, c 63, k 0, 69, k 0, k 0, k 0, k 0, 714, 715⟩
def genCtorEntry : Entry := ⟨242, 13, 56, 66, 8, c 63, k 0, 69, k 0, k 0, k 0, k 0, 731, 732⟩
def kindEntry : Entry := ⟨254, 1, 27, 40, 9, c 34, c 46, 43, k 0, k 0, k 0, k 0, 33, 34⟩
def tblEntry : Entry := ⟨242, 14, 56, 87, 11, k 0, k 0, 96, k 0, k 0, k 0, k 0, 747, 748⟩
def tblBodyEntry : Entry := ⟨242, 15, 56, 72, 12, c 78, k 0, 75, k 0, k 0, k 0, k 0, 760, 761⟩
def auxEntry : Entry := ⟨242, 16, 66, 94, 10, k 0, k 0, 56, k 0, k 0, k 0, k 0, 830, 831⟩
def auxRuleEntry : Entry := ⟨242, 17, 59, 90, 13, c 56, k 0, 111, k 0, k 0, k 0, k 0, 898, 899⟩

def motiveIhs : Child := ⟨slotMotiveEntry, 5, false, k 0, 565, 566⟩
def minorIhs : Child := ⟨slotMinorEntry, 5, false, c 151, 626, 627⟩
def clsCtors : Child := ⟨clsEntry, 7, false, c 136, 697, 698⟩
def genCtors : Child := ⟨clsEntry, 8, false, c 136, 699, 700⟩
def kinds : Child := ⟨genCtorEntry, 9, true, c 72, 734, 735⟩
def bodies : Child := ⟨tblEntry, 12, false, c 93, 749, 750⟩
def auxRules : Child := ⟨auxEntry, 13, false, c 178, 841, 842⟩

def slots : Root := ⟨4, 65, 93, c 78, c 81, 109⟩
def classes : Root := ⟨6, 66, 78, c 81, k 0, 110⟩
def tables : Root := ⟨11, 67, 96, k 0, k 0, 111⟩
def auxs : Root := ⟨10, 68, 75, k 0, k 0, 112⟩

def entries : List Entry :=
  [slotMotiveEntry, slotMinorEntry, ihEntry, clsEntry, clsCtorEntry, genCtorEntry, kindEntry, tblEntry,
    tblBodyEntry, auxEntry, auxRuleEntry]
def children : List Child := [motiveIhs, minorIhs, clsCtors, genCtors, kinds, bodies, auxRules]
def roots : List Root := [slots, classes, tables, auxs]

/-- The registers that provide a token of the ten tables. -/
inductive Source where
  | root (t : Root)
  | next (e : Entry)
  | child (t : Child)
  deriving DecidableEq

/-- The registers that request a token of the ten tables. -/
inductive Sink where
  | root (t : Root)
  | take (e : Entry)
  | child (t : Child)
  deriving DecidableEq

def Source.air : Source → Nat
  | .root _ => 242
  | .next e => e.air
  | .child t => t.entry.air

def Source.register : Source → Nat
  | .root t => t.start
  | .next e => e.give
  | .child t => t.start

def Source.selector : Source → Nat
  | .root _ => 0
  | .next e => e.selector
  | .child t => t.entry.selector

def Source.message : Source → List Swirl.Expr
  | .root t => [c 56, c 80, k t.tab, k 0, k 0, k 0, k 0, k 0]
  | .next e => e.token (k 1 +ₑ c e.index) e.b1 e.b2
  | .child t => t.token (k 0)

def Sink.air : Sink → Nat
  | .root _ => 242
  | .take e => e.air
  | .child t => t.entry.air

def Sink.register : Sink → Nat
  | .root t => t.stop
  | .take e => e.take
  | .child t => t.stop

def Sink.selector : Sink → Nat
  | .root _ => 1
  | .take e => e.selector
  | .child t => t.entry.selector

def Sink.message : Sink → List Swirl.Expr
  | .root t => [c 56, c 63, k t.tab, k 0, k 0, c t.count, t.s1, t.s2]
  | .take e => e.token (c e.index) e.a1 e.a2
  | .child t => t.token t.count

def Source.interaction (s : Source) : Interaction := ⟨225, s.message, .neg (c s.selector), 1⟩
def Sink.interaction (s : Sink) : Interaction := ⟨225, s.message, c s.selector, 1⟩

def sources : List Source := roots.map .root ++ entries.map .next ++ children.map .child
def sinks : List Sink := roots.map .root ++ entries.map .take ++ children.map .child

/-- The table codes treated here. -/
def tabs : List F := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The token names one of the other tables by a constant. -/
def otherTable (message : List Swirl.Expr) : Bool :=
  match message[2]? with
  | some (Swirl.Expr.lit t) => !tabs.contains t
  | _ => false

/-- A register on the chain bus that may name one of the ten tables is a
listed one. `Header.checkChain` checks that its count is a bit or the
negation of a bit. -/
def checkChain (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 225 || otherTable it.message ||
      (sources.any (fun s => s.air == a.id && s.register == n && s.interaction == it) ||
        sinks.any (fun s => s.air == a.id && s.register == n && s.interaction == it))) &&
  sources.all (fun s => (key.circuit.airs[s.air]?).any fun a =>
    decide (a.interactions[s.register]? = some s.interaction)) &&
  sinks.all (fun s => (key.circuit.airs[s.air]?).any fun a =>
    decide (a.interactions[s.register]? = some s.interaction))

/-! ## The complete check -/

def bus224 : List Member := [genHdr]
def bus230 : List Member := [slotMotive, slotMinor]
def bus231 : List Member := [ih]
def bus232 : List Member := [cls]
def bus233 : List Member := [clsCtor]
def bus234 : List Member := [genCtor]
def bus235 : List Member := [kind]
def bus236 : List Member := [tbl]
def bus237 : List Member := [tblBody]
def bus238 : List Member := [aux]
def bus239 : List Member := [auxStart, auxRule]

def buses : List (Nat × List Member) :=
  [(224, bus224), (230, bus230), (231, bus231), (232, bus232), (233, bus233), (234, bus234), (235, bus235),
    (236, bus236), (237, bus237), (238, bus238), (239, bus239)]

/-- The check of the first four tables and of the anchor, and the checks of
the rows, the buses and the chain registers of this file. -/
def checkInventory (key : OracleCircuit) : Bool :=
  Header.checkInventory key &&
  (buses.all fun (bus, members) => Judgment.Normal.checkBus key bus members) &&
  (rows.all fun m => (key.circuit.airs[m.air]?).any (Header.contains m)) &&
  checkChain key

end VLean.K.Nested.HeaderRest
