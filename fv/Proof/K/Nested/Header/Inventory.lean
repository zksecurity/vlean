import Proof.K.Judgment.Normal.Routing
import Proof.K.Spans

/-! The header, member, constructor, recursor and rule rows of production
AIR 242 (`group-np-seal`), and every interaction on the four buses that
authenticate them.

`crates/vlean-circuit/src/rule/nested_public/header.rs` builds the rows. The
publication row `np-seal-adm` (`seal.rs`) provides the anchor of a header
once, and the interface root AIR 70 (`crates/vlean-circuit/src/interface.rs`)
requests the admission of each rank once. A table is a chain of tokens on
bus 225 with the fields `block, first, tab, p1, p2, i, a1, a2`. This file
covers the tables 0 (members), 1 (constructors of a member), 2 (recursors)
and 3 (rules of a recursor). -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def splitAt (sel : Nat) (value : Swirl.Expr) (lo : Nat) : Split := ⟨c sel, value, lo, lo + 1⟩

def member (sel mult bus : Nat) (message zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List Split) : Member :=
  { air := 242, selector := sel, mult, bus, message, zeros, reads, splits }

/-- `NpHdr` read from the given columns, in contract order: `block, first,
q, nu, nP, L, k, nRecs, nAux, nSlots, nCls, nMinors, nRulesTot, nTbls,
recPrefix, sort, isProp, recursive`. -/
def scalars (sel : Nat) (cols : List Nat) : Interaction := need sel 222 (cols.map c)

def arrays (sel : Nat) (cols : List Nat) : Interaction := need sel 223 (cols.map c)

/-- `np-header-hdr` as the provider of the scalar header. -/
def hdr : Member :=
  member 0 548 222
    [c 56, c 80, c 167, c 136, c 121, c 102, c 99, c 124, c 112, c 130, c 115, c 118, c 127, c 133,
      c 176, c 195, c 96, c 186]
    [eq 0 176 ((c 121 +ₑ c 124) +ₑ c 127), eq 0 124 (c 99 +ₑ c 112), eq 0 60 (c 99),
      eq 0 183 (c 124), on 0 (c 102 *ₑ (k (-1) +ₑ c 102))]
    [record 0 5 56 7, record 0 5 179 7, need 0 402 [c 56, c 80, c 167]]
    [natural 0 80, natural 0 99, natural 0 102, natural 0 112, natural 0 121, natural 0 124,
      natural 0 127, natural 0 136, natural 0 167, natural 0 176,
      splitAt 0 (k (-1) +ₑ c 99) 216, splitAt 0 (k (-1) +ₑ c 112) 218]

/-- The same row as the provider of the header arrays: `params, holes,
tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, memberApps`. -/
def hdrArrays : Member :=
  { hdr with mult := 549, bus := 223, message :=
      [c 56, c 80, c 139, c 83, c 202, c 146, c 63, c 90, c 189, c 170, c 70, c 56, c 179, c 105] }

/-- `np-header-close`. The row provides nothing. Its `bus` and `message`
name the member token that it requests. -/
def close : Member :=
  member 1 1 225 [c 56, c 63, k 0, k 0, k 0, c 69, k 0, k 0]
    []
    [scalars 1 [56, 63, 102, 99, 84, 72, 69, 87, 75, 93, 78, 81, 90, 96, 105, 111, 66, 108]]
    [natural 1 69, natural 1 87, natural 1 90]

/-- `np-header-mem`: `t` 239, `slot` 208, `nIdx` 142, `nCtors` 139, `type`
258, `typeR` 267. -/
def mem : Member :=
  member 2 551 226 [c 65, c 86, c 239, c 208, c 142, c 139, c 258, c 267]
    [eq 2 277 (k 3), eq 2 278 (c 208), eq 2 279 (c 120), on 2 (c 121), eq 2 209 (k 4),
      eq 2 210 (c 163), eq 2 211 (c 258), eq 2 206 (c 163)]
    [scalars 2 [65, 86, 180, 163, 148, 117, 114, 151, 133, 157, 136, 145, 154, 160, 189, 232, 111, 199],
      arrays 2 [65, 86, 166, 98, 251, 173, 72, 105, 202, 183, 79, 65, 192, 126],
      record 2 3 276 9, record 2 6 120 6, record 2 6 202 6, record 2 7 208 24, record 2 3 258 9,
      need 2 8 [c 65, c 239, c 276], need 2 174 [c 258, c 202, c 267]]
    [natural 2 139, natural 2 142, natural 2 163, natural 2 239]

/-- `np-header-ctor`: `t` 263, `j` 96, `slot` 232, `nF` 166, `type` 273,
`typeR` 282, with the parent member's slot 118. -/
def ctor : Member :=
  member 3 552 227 [c 56, c 77, c 263, c 96, c 232, c 166, c 273, c 282]
    [eq 3 239 (c 204), eq 3 234 (c 187), eq 3 235 (c 273), eq 3 230 (c 187)]
    [scalars 3 [56, 77, 204, 187, 172, 102, 99, 175, 160, 181, 163, 169, 178, 184, 213, 256, 93, 223],
      arrays 3 [56, 77, 190, 80, 266, 197, 63, 87, 226, 207, 70, 56, 216, 105],
      record 3 6 226 6, record 3 7 232 24, record 3 3 273 9,
      need 3 226 [c 56, c 77, c 263, c 118, c 115, c 112, c 142, c 151],
      need 3 86 [c 232, c 118, c 96], need 3 174 [c 273, c 226, c 282]]
    [natural 3 96, natural 3 112, natural 3 166, natural 3 187, natural 3 204, natural 3 263]

/-- `np-header-rec-orig`: `r` 222, `a1` 56, `slot` 250, `nIdx` 178, `tgt`
281, `nRules` 190, `type` 291, `cls` 73, `gty` 86. -/
def recOrig : Member :=
  member 4 553 228 [c 59, c 83, c 222, c 250, c 178, c 281, c 190, c 291, c 73, c 86]
    [eq 4 301 (k 3), eq 4 302 (c 250), eq 4 303 (c 117), on 4 (c 118), eq 4 252 (c 114 +ₑ c 202),
      eq 4 253 (c 291), eq 4 281 (c 222)]
    [scalars 4 [59, 83, 219, 202, 184, 114, 111, 187, 172, 196, 175, 181, 193, 199, 231, 274, 108, 241],
      arrays 4 [59, 83, 205, 95, 284, 212, 66, 102, 244, 225, 76, 59, 234, 123],
      record 4 3 300 9, record 4 6 117 6, record 4 7 250 24, record 4 3 291 9,
      need 4 8 [c 234, c 222, c 300],
      need 4 226 [c 59, c 83, c 222, c 130, c 178, c 190, c 154, c 163]]
    [natural 4 56, natural 4 73, natural 4 111, natural 4 114, natural 4 175, natural 4 190,
      natural 4 202, natural 4 222, splitAt 4 ((k (-1) +ₑ (c 73 *ₑ k (-1))) +ₑ c 175) 309,
      splitAt 4 ((k (-1) +ₑ c 111) +ₑ (c 222 *ₑ k (-1))) 311]

/-- `np-header-rec-aux`: `r` 180, `a1` 56, `slot` 208, `nIdx` 136, `tgt`
239, `nRules` 148, `type` 249, `cls` 73, `gty` 86. -/
def recAux : Member :=
  member 5 554 228 [c 59, c 83, c 180, c 208, c 136, c 239, c 148, c 249, c 73, c 86]
    [eq 5 259 (k 3), eq 5 260 (c 208), eq 5 261 (c 117), on 5 (c 118), eq 5 210 (c 114 +ₑ c 160),
      eq 5 211 (c 249), eq 5 239 (c 111)]
    [scalars 5 [59, 83, 177, 160, 142, 114, 111, 145, 130, 154, 133, 139, 151, 157, 189, 232, 108, 199],
      arrays 5 [59, 83, 163, 95, 242, 170, 66, 102, 202, 183, 76, 59, 192, 123],
      record 5 3 258 9, record 5 6 117 6, record 5 7 208 24, record 5 3 249 9,
      need 5 8 [c 192, c 180, c 258]]
    [natural 5 56, natural 5 73, natural 5 111, natural 5 114, natural 5 133, natural 5 148,
      natural 5 160, natural 5 180, splitAt 5 ((k (-1) +ₑ (c 73 *ₑ k (-1))) +ₑ c 133) 267,
      splitAt 5 ((c 111 *ₑ k (-1)) +ₑ c 180) 269]

/-- `np-header-rule-orig`: `r` 162, `j` 120, `ctor` 63, `nf` 135, `rhs`
171, `gen` 108. -/
def ruleOrig : Member :=
  member 6 555 229 [c 56, c 105, c 162, c 120, c 63, c 135, c 171, c 108]
    [on 6 (c 176), on 6 (c 177)]
    [scalars 6 [56, 105, 159, 156, 141, 126, 123, 144, 129, 150, 132, 138, 147, 153, 165, 180, 117, 168],
      record 6 3 171 9, need 6 227 [c 56, c 105, c 162, c 120, c 63, c 135, c 87, c 96]]
    [natural 6 120, natural 6 123, natural 6 126, natural 6 156, natural 6 162,
      splitAt 6 ((c 126 +ₑ c 156) +ₑ (c 178 *ₑ k (-1))) 187,
      splitAt 6 ((k (-1) +ₑ c 123) +ₑ (c 162 *ₑ k (-1))) 189]

/-- `np-header-rule-aux`: `r` 144, `j` 102, `ctor` 63, `nf` 117, `rhs`
153, `gen` 90. -/
def ruleAux : Member :=
  member 7 556 229 [c 56, c 87, c 144, c 102, c 63, c 117, c 153, c 90]
    [on 7 (c 158), on 7 (c 159)]
    [scalars 7 [56, 87, 141, 138, 123, 108, 105, 126, 111, 132, 114, 120, 129, 135, 147, 162, 99, 150],
      record 7 3 153 9]
    [natural 7 102, natural 7 105, natural 7 108, natural 7 138, natural 7 144,
      splitAt 7 ((c 108 +ₑ c 138) +ₑ (c 160 *ₑ k (-1))) 169,
      splitAt 7 ((c 105 *ₑ k (-1)) +ₑ c 144) 171]

/-- `np-seal-adm`: `block` 56, `first` 74, and its own rank 132. Its `bus`
and `message` name the anchor that it provides once. -/
def adm : Member :=
  member 51 51 402 [c 56, c 74, c 132] [] [need 51 59 [k 1, c 56, c 74, c 132]] []

def rows : List Member :=
  [hdr, hdrArrays, close, mem, ctor, recOrig, recAux, ruleOrig, ruleAux, adm]

/-- The contents of a row and the bit constraint of its selector. The
provider register is checked with its bus. -/
def contains (m : Member) (a : Air) : Bool :=
  Range.requestCountBit a.zeros (c m.selector) && m.zeros.all a.zeros.contains &&
    m.reads.all a.interactions.contains && m.splits.all (·.matches a)

/-! ## The chain tokens -/

/-- The row of a table entry. It requests the token of its own index at
register `take` and provides the next one at register `give`. -/
structure Entry where
  selector : Nat
  block : Nat
  first : Nat
  tab : F
  parent : Swirl.Expr
  index : Nat
  sum : Swirl.Expr
  total : Swirl.Expr
  take : Nat
  give : Nat
  deriving DecidableEq

def Entry.token (e : Entry) (i sum : Swirl.Expr) : List Swirl.Expr :=
  [c e.block, c e.first, k e.tab, e.parent, k 0, i, sum, k 0]

/-- A table that belongs to an entry row. The row starts it at register
`start` and closes it at its own count at register `stop`. -/
structure Child where
  entry : Entry
  tab : F
  count : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq

def Child.token (x : Child) (i : Swirl.Expr) : List Swirl.Expr :=
  [c x.entry.block, c x.entry.first, k x.tab, c x.entry.index, k 0, i, k 0, k 0]

/-- A table that the header row starts and the close row ends. -/
structure Root where
  tab : F
  start : Nat
  count : Nat
  sum : Swirl.Expr
  stop : Nat
  deriving DecidableEq

def memEntry : Entry := ⟨2, 65, 86, 0, k 0, 239, k 0, k 0, 174, 175⟩
def ctorEntry : Entry := ⟨3, 56, 77, 1, c 263, 96, k 0, k 0, 247, 248⟩
def recOrigEntry : Entry := ⟨4, 59, 83, 2, k 0, 222, c 56, c 56 +ₑ c 190, 320, 321⟩
def recAuxEntry : Entry := ⟨5, 59, 83, 2, k 0, 180, c 56, c 56 +ₑ c 148, 395, 396⟩
def ruleOrigEntry : Entry := ⟨6, 56, 105, 3, c 162, 120, k 0, k 0, 451, 452⟩
def ruleAuxEntry : Entry := ⟨7, 56, 87, 3, c 144, 102, k 0, k 0, 503, 504⟩

def ctorTable : Child := ⟨memEntry, 1, 139, 176, 177⟩
def ruleOrigTable : Child := ⟨recOrigEntry, 3, 190, 322, 323⟩
def ruleAuxTable : Child := ⟨recAuxEntry, 3, 148, 397, 398⟩

def memTable : Root := ⟨0, 63, 69, k 0, 107⟩
def recTable : Root := ⟨2, 64, 87, c 90, 108⟩

/-- The registers that provide a token of the four tables. -/
inductive Source where
  | root (t : Root)
  | next (e : Entry)
  | child (t : Child)
  deriving DecidableEq

/-- The registers that request a token of the four tables. -/
inductive Sink where
  | root (t : Root)
  | take (e : Entry)
  | child (t : Child)
  deriving DecidableEq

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
  | .next e => e.token (k 1 +ₑ c e.index) e.total
  | .child t => t.token (k 0)

def Sink.register : Sink → Nat
  | .root t => t.stop
  | .take e => e.take
  | .child t => t.stop

def Sink.selector : Sink → Nat
  | .root _ => 1
  | .take e => e.selector
  | .child t => t.entry.selector

def Sink.message : Sink → List Swirl.Expr
  | .root t => [c 56, c 63, k t.tab, k 0, k 0, c t.count, t.sum, k 0]
  | .take e => e.token (c e.index) e.sum
  | .child t => t.token (c t.count)

def Source.interaction (s : Source) : Interaction := ⟨225, s.message, .neg (c s.selector), 1⟩
def Sink.interaction (s : Sink) : Interaction := ⟨225, s.message, c s.selector, 1⟩

def entries : List Entry :=
  [memEntry, ctorEntry, recOrigEntry, recAuxEntry, ruleOrigEntry, ruleAuxEntry]
def children : List Child := [ctorTable, ruleOrigTable, ruleAuxTable]
def roots : List Root := [memTable, recTable]

def sources : List Source := roots.map .root ++ entries.map .next ++ children.map .child
def sinks : List Sink := roots.map .root ++ entries.map .take ++ children.map .child

/-- The four table codes treated here. -/
def tabs : List F := [0, 1, 2, 3]

/-- The count of an interaction is a bit or the negation of a bit. -/
def singleCount (a : Air) (it : Interaction) : Bool :=
  Range.requestCountBit a.zeros it.count ||
    match it.count with
    | .neg e => Range.requestCountBit a.zeros e
    | _ => false

def checkSingle (key : OracleCircuit) (bus : Nat) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != bus || singleCount a it

/-- The token names one of the other tables by a constant. -/
def otherTable (message : List Swirl.Expr) : Bool :=
  match message[2]? with
  | some (Swirl.Expr.lit t) => !tabs.contains t
  | _ => false

/-- Every register on the chain bus counts zero, one or minus one. A
register that may name one of the four tables is a listed one. -/
def checkChain (key : OracleCircuit) : Bool :=
  checkSingle key 225 &&
  (key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 225 || otherTable it.message ||
      (a.id == 242 && (sources.any (fun s => s.register == n && s.interaction == it) ||
        sinks.any (fun s => s.register == n && s.interaction == it)))) &&
  (key.circuit.airs[242]?).any fun a =>
    sources.all (fun s => decide (a.interactions[s.register]? = some s.interaction)) &&
    sinks.all (fun s => decide (a.interactions[s.register]? = some s.interaction))

/-! ## The anchor -/

def anchorGive : Interaction := ⟨402, [c 56, c 74, c 132], .neg (c 51), 1⟩
def anchorTake : Interaction := ⟨402, [c 56, c 80, c 167], c 0, 1⟩

/-- The anchor has the header row as its requester and the publication row
as its provider. -/
def checkAnchor (key : OracleCircuit) : Bool :=
  checkSingle key 402 &&
  (key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 402 || (a.id == 242 && ((n == 50 && it == anchorTake) || (n == 1807 && it == anchorGive)))) &&
  (key.circuit.airs[242]?).any fun a =>
    decide (a.interactions[50]? = some anchorTake) && decide (a.interactions[1807]? = some anchorGive)

def admissionGive : Interaction := ⟨131, [c 132], .neg (c 51), 1⟩
def admissionTake : Interaction := ⟨131, [c 1], c 0, 1⟩

/-- The interface roots request strictly increasing ranks. Column 5 is one
exactly when the next row is live. -/
def rootConstraints : List Swirl.Expr :=
  [.mul .transition (.sub (c 5) (.next 0)), on 0 (k (-1) +ₑ c 0), on 5 (k (-1) +ₑ c 5),
    .mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 5)]

def rootStep : Swirl.Expr := (k (-1) +ₑ .next 1) +ₑ (c 1 *ₑ k (-1))

def checkRoots (a : Air) : Bool :=
  rootConstraints.all a.zeros.contains &&
  (⟨c 0, c 1, 6, 7⟩ : Split).matches a && (⟨c 5, rootStep, 8, 9⟩ : Split).matches a

/-- On the admission bus every request comes from an interface root, and
the publication row is one of the providers. -/
def checkAdmission (key : OracleCircuit) : Bool :=
  checkSingle key 131 &&
  (key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 131 || (a.id == 70 && n == 6 && it == admissionTake) ||
      match it.count with
      | .neg e => Range.requestCountBit a.zeros e
      | _ => false) &&
  (key.circuit.airs[70]?).any checkRoots &&
  (key.circuit.airs[242]?).any fun a => decide (a.interactions[1799]? = some admissionGive)

/-! ## The complete check -/

def bus222 : List Member := [hdr]
def bus223 : List Member := [hdrArrays]
def bus226 : List Member := [mem]
def bus227 : List Member := [ctor]
def bus228 : List Member := [recOrig, recAux]
def bus229 : List Member := [ruleOrig, ruleAux]

def buses : List (Nat × List Member) :=
  [(222, bus222), (223, bus223), (226, bus226), (227, bus227), (228, bus228), (229, bus229)]

def checkInventory (key : OracleCircuit) : Bool :=
  (buses.all fun (bus, members) => Judgment.Normal.checkBus key bus members) &&
  ((key.circuit.airs[242]?).any fun a => rows.all (contains · a)) &&
  checkChain key && checkAnchor key && checkAdmission key && Spans.checkInventory key

end VLean.K.Nested.Header
