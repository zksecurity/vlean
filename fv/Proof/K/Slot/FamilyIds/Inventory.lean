import Proof.J0.AddressHeader
import Proof.K.Nested.Publication.Inventory
import Proof.K.Family.Direct.Inventory

/-! The rows behind the interface root of a block.

`crates/vlean-circuit/src/interface.rs` builds them. AIR 70 starts and ends
the fold of one admission rank, AIR 71 absorbs one member, AIRs 73 to 75
compute the interface of a member, and AIR 72 absorbs one rule of a recursor.
The rows that publish a member provide its fields once on bus 133 and its
coordinates on bus 132, and they read the interface root on bus 139 into the
member's address. This file lists these rows, and every register on the six
buses that tie them together. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record)
open Nested.Header (contains splitAt)
open Nested.Publication (digest headerCall)
open Family.Direct (setupStep shifted)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## Registers -/

/-- A register requests, provides exactly once, or provides any number of times. -/
inductive Flow
  | take
  | once
  | serve
  deriving DecidableEq

/-- A register of a selected row, with its count up to sign. -/
structure Port where
  rule : Member
  flow : Flow
  message : List Swirl.Expr
  count : Swirl.Expr

def Port.interaction (p : Port) (bus : Nat) : Interaction :=
  match p.flow with
  | .take => ⟨bus, p.message, p.count, 1⟩
  | .once => ⟨bus, p.message, .neg p.count, 1⟩
  | .serve => ⟨bus, p.message, .neg p.count, 0⟩

/-- A nonzero value of the count needs the selector. -/
def gated (zeros : List Swirl.Expr) (gate : Nat) : Swirl.Expr → Bool
  | .cur m => m == gate || zeros.contains ((k 1 -ₑ c gate) *ₑ c m) ||
      zeros.contains ((k 1 +ₑ c gate *ₑ k (-1)) *ₑ c m)
  | .mul (.cur m) _ => m == gate
  | _ => false

def Port.check (p : Port) (a : Air) : Bool :=
  gated a.zeros p.rule.selector p.count &&
    (p.flow == .serve || Range.requestCountBit a.zeros p.count) && contains p.rule a

/-- The bus has no other register than the listed ones. -/
def checkPorts (key : OracleCircuit) (bus : Nat) (ports : List Port) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != bus || ports.any fun p => a.id == p.rule.air && it == p.interaction bus) &&
  ports.all fun p => (key.circuit.airs[p.rule.air]?).any p.check

/-! ## The fold -/

/-- A row with the given contents. The rows of this file are checked by their
registers and not by a provider. -/
def rule (air selector : Nat) (zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List Split) : Member :=
  { air, selector, zeros, reads, splits, bus := 0, message := [], mult := 0 }

/-- The register of a message that every selected row provides once. -/
def give (bus : Nat) (message : List Swirl.Expr) : Interaction := ⟨bus, message, .neg (c 0), 1⟩

/-- One compression of the tables before AIR 211. -/
def absorb (sel left right out : Nat) : Interaction :=
  need sel 2 (digest left ++ digest right ++
    (List.range 8).map fun i => c (out + i) +ₑ c (left + i) *ₑ k (-1))

/-- The state after `position` members: `rank, total, position`, the last
role and indices, and the digest. -/
def rootGive : List Swirl.Expr := [c 1, c 2, k 0, k 0, k 0, k 0] ++ digest 10
def rootTake : List Swirl.Expr := [c 1, c 2, c 2, c 26, c 27, c 28] ++ digest 18

def root : Member :=
  rule 70 0 []
    [need 0 131 [c 1], headerCall 0 [k 61, c 2, k 0, k 0, k 0, k 0, k 0, k 0] 10, need 0 138 rootTake]
    [splitAt 0 (c 1) 6, splitAt 0 (c 2) 3]

def stepTake : List Swirl.Expr := [c 1, c 2, c 3, c 10, c 11, c 12] ++ digest 16
def stepGive : List Swirl.Expr := [c 1, c 2, k 1 +ₑ c 3, c 13, c 14, c 15] ++ digest 69

/-- The test `left = right` with its flag and inverse. -/
def same (left right flag : Nat) : List Swirl.Expr :=
  [on 0 ((c left +ₑ c right *ₑ k (-1)) *ₑ c flag),
    on 0 ((c left +ₑ c right *ₑ k (-1)) *ₑ c (flag + 1) -ₑ (k 1 +ₑ c flag *ₑ k (-1)))]

/-- `right < left` where the gate holds. -/
def above (gate left right low : Nat) : Split :=
  ⟨c gate, (k (-1) +ₑ c left) +ₑ c right *ₑ k (-1), low, low + 1⟩

/-- The member at 13 to 15 follows the member at 10 to 12, unless the
position 3 is zero. -/
def step : Member :=
  rule 71 0
    ([on 0 (c 3 *ₑ c 24), on 0 (c 3 *ₑ c 25 -ₑ (k 1 +ₑ c 24 *ₑ k (-1))),
      c 0 *ₑ (k 1 +ₑ c 24 *ₑ k (-1)) -ₑ c 26,
      c 26 *ₑ (k 1 +ₑ c 27 *ₑ k (-1)) -ₑ c 29, c 26 *ₑ c 27 -ₑ c 32,
      c 32 *ₑ (k 1 +ₑ c 33 *ₑ k (-1)) -ₑ c 35, c 32 *ₑ c 33 -ₑ c 38,
      c 38 *ₑ (k 1 +ₑ c 39 *ₑ k (-1)) -ₑ c 41, c 38 *ₑ c 39 -ₑ c 44, on 0 (c 44)] ++
      same 13 10 27 ++ same 14 11 33 ++ same 15 12 39)
    [need 0 138 stepTake, need 0 137 ([c 1, c 13, c 14, c 15] ++ digest 45),
      headerCall 0 [k 59, c 13, c 14, c 15, k 0, k 0, k 0, k 0] 53, absorb 0 53 45 61, absorb 0 16 61 69,
      FamilyIds.give 138 stepGive]
    [splitAt 0 (c 2) 4, splitAt 0 (c 3) 6, splitAt 0 ((k (-1) +ₑ c 2) +ₑ c 3 *ₑ k (-1)) 8,
      above 29 13 10 30, above 35 14 11 36, above 41 15 12 42]

/-! ## The interfaces of the members -/

/-- The columns of an interface row: the role, the fields after the arity,
the state after the header, and the type digest. -/
structure Kind where
  air : Nat
  role : F
  tag : F
  fields : List Swirl.Expr
  type : Nat
  state : Nat

def former : Kind := ⟨73, 0, 68, [c 28, c 29, c 30, c 31, k 0, k 0], 32, 40⟩
def ctor : Kind := ⟨74, 1, 69, [c 28, c 29, k 0, k 0, k 0, k 0], 30, 38⟩
def recursor : Kind := ⟨75, 2, 70, [c 28, c 29, c 30, c 31, c 32, c 33], 34, 42⟩

/-- The state of a recursor after `j` rules: `rank, slot, j` and the digest. -/
def rulesGive : List Swirl.Expr := [c 1, c 2, k 0] ++ digest 58
def rulesTake : List Swirl.Expr := [c 1, c 2, c 33] ++ digest 66

def Kind.coordinates (x : Kind) : List Swirl.Expr := [c 1, c 2, k x.role, c 26, c 27]

def Kind.reads (x : Kind) : List Interaction :=
  [record 0 7 2 24, need 0 132 x.coordinates, need 0 133 (x.coordinates ++ c 4 :: x.fields),
    headerCall 0 (k x.tag :: c 4 :: x.fields) x.state, absorb 0 x.state 10 (x.state + 8),
    absorb 0 (x.state + 8) x.type (x.state + 16)]

/-- The state after the type, or after the last rule. -/
def Kind.output (x : Kind) : Nat := if x.role = 2 then x.state + 24 else x.state + 16

def Kind.give (x : Kind) : List Swirl.Expr := [c 1, k x.role, c 26, c 27] ++ digest x.output

def Kind.rule (x : Kind) : Member :=
  FamilyIds.rule x.air 0 [] (FamilyIds.give 137 x.give :: x.reads ++
    if x.role = 2 then [need 0 135 rulesTake] else []) []

def kinds : List Kind := [former, ctor, recursor]

/-- One rule of the recursor at 2. -/
def ruleTake : List Swirl.Expr := [c 1, c 2, c 3] ++ digest 94
def ruleGive : List Swirl.Expr := [c 1, c 2, k 1 +ₑ c 3] ++ digest 102

def rules : Member := rule 72 0 [] [need 0 135 ruleTake, absorb 0 94 86 102] [splitAt 0 (c 3) 7]

/-! ## The rows that publish a member -/

/-- How the row bounds the index of a constructor in its member. -/
inductive Ordinal
  | none
  | natural (col : Nat)
  /-- The index before `col`, which the row reads from the array at 6. -/
  | entry (col : Nat)

/-- The registers of a provider row for the member at `slot`. The state after
the header of the bound root is at `state`. The bound root, the mask, and the
state after the address header follow in steps of eight. -/
structure Place where
  air : Nat
  register : Nat
  gate : Nat
  slot : Nat
  rank : Nat
  role : F
  /-- The column of the index of the member, or none for index zero. -/
  index : Option Nat
  ordinal : Ordinal
  fields : List Swirl.Expr
  /-- The gate of the fields and the multiplicity of the coordinates. -/
  sent : Nat
  lookups : Nat
  /-- The public flag of the slot and its complement. -/
  flag : Nat
  root : Nat
  interfaces : Nat
  state : Nat
  /-- The block's own privacy flag. Other rows read the flag as zero. -/
  hidden : Option Nat
  /-- The setup state of the address header, for a row without its own. -/
  header : Option Nat

def places : List Place :=
  [⟨212, 141, 0, 29, 372, 0, some 89, .none, [c 31, c 223, c 114, c 66, c 434, k 0, k 0],
      553, 769, 606, 425, 608, 616, some 433, none⟩,
    ⟨212, 159, 0, 233, 372, 2, some 89, .none, [c 235, c 223, c 114, c 26, c 163, c 86, c 66],
      554, 774, 698, 425, 608, 700, some 433, none⟩,
    ⟨212, 320, 1, 166, 424, 1, some 148, .natural 163, [c 168, c 283, c 117, k 0, k 0, k 0, k 0],
      523, 786, 621, 431, 623, 631, some 429, none⟩,
    ⟨213, 60, 0, 8, 68, 0, none, .none, [c 10, k 0, k 0, k 0, k 0, k 0, k 0],
      264, 434, 286, 232, 288, 296, none, some 14⟩,
    ⟨213, 74, 0, 35, 68, 2, none, .none, [c 37, k 0, k 0, k 1, k 0, k 0, k 0],
      223, 439, 362, 232, 288, 364, none, some 15⟩,
    ⟨213, 142, 1, 8, 97, 0, none, .none, [c 10, k 0, k 0, c 36, c 204, k 0, k 0],
      270, 449, 292, 238, 294, 302, none, some 14⟩,
    ⟨213, 156, 1, 48, 97, 2, none, .none, [c 50, k 0, k 0, k 1, c 36, k 0, c 36],
      229, 454, 368, 238, 294, 370, none, some 15⟩,
    ⟨213, 225, 2, 8, 97, 0, none, .none, [c 10, k 0, k 0, c 36, c 206, k 0, k 0],
      273, 465, 295, 241, 297, 305, none, some 14⟩,
    ⟨213, 239, 2, 48, 97, 2, none, .none, [c 50, k 0, k 0, k 1, c 36, c 207, c 36],
      232, 470, 371, 241, 297, 373, none, some 15⟩,
    ⟨214, 55, 0, 13, 21, 1, none, .entry 170, [c 73, k 0, k 0, k 0, k 0, k 0, k 0],
      276, 551, 361, 267, 363, 371, none, none⟩,
    ⟨214, 128, 1, 13, 21, 1, none, .entry 178, [c 73, k 0, k 1, k 0, k 0, k 0, k 0],
      388, 560, 473, 379, 475, 483, none, none⟩,
    ⟨214, 202, 2, 13, 22, 1, none, .entry 184, [c 74, k 0, k 1, k 0, k 0, k 0, k 0],
      362, 569, 447, 353, 449, 457, none, none⟩,
    ⟨242, 1905, 52, 184, 236, 2, some 121, .none, [c 186, c 142, c 178, c 136, c 139, k 0, c 181],
      280, 602, 357, 241, 359, 367, none, none⟩,
    ⟨242, 1930, 52, 74, 236, 0, some 121, .none, [c 157, c 142, c 178, c 181, c 223, k 0, k 0],
      431, 608, 482, 241, 359, 484, none, none⟩,
    ⟨242, 2039, 53, 176, 234, 2, some 110, .none, [c 178, c 131, c 167, c 125, c 128, k 0, c 170],
      262, 614, 350, 239, 352, 360, none, none⟩,
    ⟨242, 2148, 54, 74, 258, 1, some 128, .natural 134, [c 173, c 158, c 152, k 0, k 0, k 0, k 0],
      346, 621, 389, 263, 391, 399, none, none⟩]

def Place.member (p : Place) : Swirl.Expr := (p.index.map c).getD (k 0)

def Ordinal.expr : Ordinal → Swirl.Expr
  | .none => k 0
  | .natural col => c col
  | .entry col => k (-1) +ₑ c col

def Place.coordinates (p : Place) : List Swirl.Expr :=
  [c p.rank, c p.slot, k p.role, p.member, p.ordinal.expr]

def Place.opened (p : Place) : Swirl.Expr := c p.gate *ₑ c (p.flag + 1)

/-- The state after the address. -/
def Place.address (p : Place) : Nat := if p.header.isSome then p.state + 24 else p.state + 32

def Place.isPublic (p : Place) : Interaction × Swirl.Expr :=
  match p.hidden with
  | some h => (need p.gate 127 [c p.slot, c h], on p.gate ((k 1 +ₑ c h *ₑ k (-1)) -ₑ c p.sent))
  | none => (need p.gate 127 [c p.slot, k 0], on p.gate (k 1 -ₑ c p.sent))

def Place.zeros (p : Place) : List Swirl.Expr :=
  [p.isPublic.2, on p.gate ((k 1 +ₑ c p.flag *ₑ k (-1)) -ₑ c (p.flag + 1))] ++
    (List.range 8).map fun n => on p.gate
      (c p.flag *ₑ (c (p.root + n) +ₑ c (p.state + 8 + n) *ₑ k (-1)) -ₑ c (p.state + 16 + n))

/-- The compressions of the address after the bound root. -/
def Place.closing (p : Place) : List Interaction :=
  match p.header with
  | some slot => [setupStep (c p.gate) slot (shifted (p.state + 8) (p.state + 16)) (p.state + 24)]
  | none => [headerCall p.gate addressExpr![k 54, k p.role, p.member, p.ordinal.expr] (p.state + 24),
      need p.gate 2 (digest (p.state + 24) ++ shifted (p.state + 8) (p.state + 16) ++
        (List.range 8).map fun n => c (p.state + 24 + n) *ₑ k (-1) +ₑ c (p.state + 32 + n))]

def Ordinal.reads (gate : Nat) : Ordinal → List Interaction
  | .entry col => [need gate 8 [c 6, k (-1) +ₑ c col, c 14]]
  | _ => []

def Ordinal.splits (gate : Nat) : Ordinal → List Split
  | .natural col => [LevelNorm.natural gate col]
  | _ => []

def Place.fieldsGive (p : Place) : Interaction :=
  ⟨133, p.coordinates ++ p.fields, .neg (c p.gate *ₑ c p.sent), 1⟩

def Place.reads (p : Place) : List Interaction :=
  [p.isPublic.1, need p.gate 127 [c p.slot, c p.flag], p.fieldsGive,
    ⟨139, c p.rank :: digest p.interfaces, p.opened, 1⟩,
    setupStep p.opened 17 (digest p.root) p.state,
    { GroupedExport.compressStep p.gate p.state p.interfaces (p.state + 8) with count := p.opened }] ++
    p.closing ++ p.ordinal.reads p.gate

def Place.rule (p : Place) : Member :=
  FamilyIds.rule p.air p.gate p.zeros p.reads
    ((p.index.map (LevelNorm.natural p.gate)).toList ++ p.ordinal.splits p.gate)

/-! ## The buses -/

def take (m : Member) (message : List Swirl.Expr) : Port := ⟨m, .take, message, c 0⟩
def once (m : Member) (message : List Swirl.Expr) : Port := ⟨m, .once, message, c 0⟩

/-- `interface-root`: the rank and the digest of the fold. -/
def roots : List Port :=
  ⟨root, .serve, c 1 :: digest 18, c 29⟩ ::
    places.map fun p => ⟨p.rule, .take, c p.rank :: digest p.interfaces, p.opened⟩

/-- `interface-fold` -/
def folds : List Port := [once root rootGive, take root rootTake, take step stepTake, once step stepGive]

/-- `interface-item` -/
def items : List Port :=
  take step ([c 1, c 13, c 14, c 15] ++ digest 45) :: kinds.map fun x => once x.rule x.give

/-- `interface-rec-fold` -/
def folded : List Port :=
  [once recursor.rule rulesGive, take recursor.rule rulesTake, take rules ruleTake, once rules ruleGive]

/-- `interface-fields` -/
def fields : List Port :=
  (kinds.map fun x => take x.rule (x.coordinates ++ c 4 :: x.fields)) ++
    places.map fun p => ⟨p.rule, .once, p.coordinates ++ p.fields, c p.gate *ₑ c p.sent⟩

def buses : List (Nat × List Port) := [(133, fields), (135, folded), (137, items), (138, folds), (139, roots)]

/-- `interface-coordinate`. Only the providers matter: a unit request has an
answer from a row that publishes the slot. -/
def checkCoordinates (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != 132 || Range.requestCountBit a.zeros it.count || places.any fun p =>
      a.id == p.air && it == ⟨132, p.coordinates, .neg (c p.lookups), 0⟩ &&
        gated a.zeros p.gate (c p.lookups)) &&
  places.all fun p => (key.circuit.airs[p.air]?).any (contains p.rule)

/-- The listed places are the grouped routes, with the same address. -/
def checkRoutes : Bool :=
  (ExportCore.routes.filter fun route => [212, 213, 214, 242].contains route.air).all fun route =>
    places.any fun p => p.air == route.air && p.register == route.register && p.gate == route.gateCol &&
      p.slot == route.occurrence && match route.computation with
        | .chain _ (.row address) _ _ _ => p.address == address
        | _ => false

example : checkRoutes = true := by decide

def checkInventory (key : OracleCircuit) : Bool :=
  (buses.all fun (bus, ports) => checkPorts key bus ports) && checkCoordinates key

end VLean.K.Slot.FamilyIds
