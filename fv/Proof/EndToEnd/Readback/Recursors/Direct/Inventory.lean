import Proof.K.History.Direct

/-! The registers of the two rows of AIR 213 that head a direct block, as the
providers of the block's header on bus 52. The commitments listed here tie the
two slots of the block to its root: the header of the root (tag 52) with its
number of formers, the interface header (tag 58) under the privacy flag of each
slot, and the two addresses (tag 54). The members `admDirect` and `admProp` of
`Constructors.Inventory` leave out these requests.

Rust: `crates/vlean-circuit/src/rule/inductive.rs`, `Rule::direct_admission`,
`Rule::publish_inductive` and `Rule::publish_inductive_member`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors.Direct
open Swirl K
open K.LevelNorm (Member on eq need)
open K.Judgment.Normal (record)
open K.Family.Empty (setupStep cols shifted)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `adm-direct`, whose sort is positive, or `adm-direct-prop`. -/
abbrev Rule := K.Family.Direct.Kind

/-- The columns that publish one slot of the block: its privacy flag, the
negated flag, the state after the interface header, the interface, the
correction of a private slot, the computed address and the stored one. -/
structure Site where
  slot : Nat
  flag : Nat
  visible : Nat
  start : Nat
  bound : Nat
  shift : Nat
  address : Nat
  stored : Nat

def formerSite (t : Rule) : Site :=
  ⟨8, 292 + t.late, 293 + t.late, 302 + t.late, 310 + t.late, 318 + t.late, 326 + t.late, 24⟩

def recursorSite (t : Rule) : Site :=
  ⟨48, 368 + t.late, 369 + t.late, 370 + t.late, 378 + t.late, 386 + t.late, 394 + t.late, 64⟩

/-- The constraints of one slot. The correction is zero on a public slot. -/
def Site.zeros (x : Site) (sel root : Nat) : List Swirl.Expr :=
  on sel ((k 1 +ₑ c x.flag *ₑ k (-1)) -ₑ c x.visible) ::
    (List.range 8).map (fun i =>
      on sel (c x.flag *ₑ (c (root + i) +ₑ c (x.bound + i) *ₑ k (-1)) -ₑ c (x.shift + i))) ++
    (List.range 8).map (fun i => eq sel (x.address + i) (c (x.stored + i)))

/-- The requests of one slot. The header of its address is at setup slot
`header`, and the interface header at setup slot 17. -/
def Site.reads (x : Site) (sel root interfaces header : Nat) : List Interaction :=
  [record sel 7 x.slot 24, need sel 127 [c x.slot, k 0], need sel 127 [c x.slot, c x.flag],
    setupStep (c sel *ₑ c x.visible) 17 (cols root) x.start,
    { GroupedExport.compressStep sel x.start interfaces x.bound with count := c sel *ₑ c x.visible },
    setupStep (c sel) header (shifted x.bound x.shift) x.address]

/-- The row of a direct rule as the provider of its block header. The root 238
of the block absorbs the constructor chain 205 after the header of the state
230, which holds the number of universes 10, no parameters and one former. The
columns after 204 are displaced by `late`. -/
def header (t : Rule) : Member where
  air := 213
  selector := t.selector
  mult := t.firstMult + 15
  bus := 52
  message := [c 8, c 48, c 32, c 42, c 72, c (121 + t.early), t.propFlag, c 97, c 39] ++
    cols (238 + t.late)
  zeros := (formerSite t).zeros t.selector (238 + t.late) ++
    (recursorSite t).zeros t.selector (238 + t.late)
  reads := [GroupedExport.headerStep t.selector 52 10 [k 0, k 1, k 0, k 0, k 0, k 0] (230 + t.late),
      GroupedExport.compressStep t.selector (230 + t.late) (205 + t.late) (238 + t.late)] ++
    (formerSite t).reads t.selector (238 + t.late) (294 + t.late) 14 ++
    (recursorSite t).reads t.selector (238 + t.late) (294 + t.late) 15
  splits := []

def headers : List Member := [header .positive, header .prop]

/-- Bus 52 has these two providers. Every other interaction on it is a request. -/
def checkInventory (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 52 headers

end VLean.EndToEnd.Recursors.Direct
