import Proof.J0.AddressHeader
import Proof.K.Nested.Header
import Proof.K.GroupedExport.Nested
import Proof.K.RecItem
import Proof.K.Privacy
import Proof.K.Slot.SourceRow

/-! The last ten rules of `docs/nested-public/seal.md`, from `np-seal-spec-nil`
to `np-seal-publish-rule`, as rows of production AIR 242 (`group-np-seal`).
`crates/vlean-circuit/src/rule/nested_public/seal.rs` builds them.

Five rows commit to the specification of a block. A constructor chain on bus
410 starts with a member's header, name and type, and absorbs the name and the
type of each constructor. The chain on bus 409 starts with the block header
and absorbs the final state of each member. Bus 411 holds its state after the
last member, which is the block root.

The admission row requests the certificate of the block (bus 408) and starts
the publication chain on bus 412. A row of this chain publishes one recursor,
and for an original member also its inductive type. Bus 413 connects a
recursor's row with the rows of its rules. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl ExportCore
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record)
open Header (member scalars splitAt contains)
open GroupedExport (compressStep hashRequest)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def digest (start : Nat) : List Swirl.Expr := (Limbs.row start).exprs

/-- The gated equalities of the digest at `dst` with the digest at `src`. -/
def copies (sel dst src : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => eq sel (dst + i) (c (src + i))

/-- The compression of an eight-field header into the zero state. -/
def headerCall (sel : Nat) (fields : List Swirl.Expr) (state : Nat) : Interaction :=
  need sel 2 (List.replicate 8 (k 0) ++ fields ++ digest state)

/-! ## The specification chains -/

/-- `block` 56, `first` 63, `nP` 84, `nu` 99, block length 60. -/
def specNil : Member :=
  member 46 596 409 ([c 56, c 63, k 0, k 0] ++ digest 126 ++ [k 0])
    (copies 46 126 118)
    [record 46 5 56 7,
      scalars 46 [56, 63, 102, 99, 84, 72, 69, 87, 75, 93, 78, 81, 90, 96, 105, 111, 66, 108],
      headerCall 46 [k 52, c 99, c 84, c 60, k 0, k 0, k 0, k 0] 118]
    []

/-- `t` 129, member slot 105 with type 108 and name 113, `nCtors` 75, axioms 141. -/
def specCtorNil : Member :=
  member 47 597 410 ([c 56, c 72, c 129, k 0] ++ digest 195 ++ [c 141])
    (eq 47 106 (k 4) :: copies 47 195 187)
    [record 47 7 105 24, need 47 226 [c 56, c 72, c 129, c 105, c 78, c 75, c 132, c 152],
      need 47 55 ([c 56, c 108] ++ digest 163), need 47 78 [c 56, c 108, c 141],
      headerCall 47 [k 53, c 75, k 0, k 0, k 0, k 0, k 0, k 0] 171,
      compressStep 47 171 113 179, compressStep 47 179 163 187]
    []

/-- `t` 169, `j` 117, constructor slot 63 with type 66 and name 71, axioms 172. -/
def specCtorStep : Member :=
  member 48 598 410 ([c 56, c 114, c 169, k 1 +ₑ c 117] ++ digest 217 ++ [c 120])
    (eq 48 64 (k 5) :: copies 48 217 209)
    [record 48 7 63 24, need 48 227 [c 56, c 114, c 169, c 117, c 63, c 131, c 87, c 96],
      need 48 55 ([c 56, c 66] ++ digest 185), need 48 78 [c 56, c 66, c 172],
      need 48 410 ([c 56, c 114, c 169, c 117] ++ digest 193 ++ [c 158]),
      need 48 38 [c 120, c 158, c 172, k 0],
      compressStep 48 193 71 201, compressStep 48 201 185 209]
    [natural 48 117]

/-- `t` 132, `offset` 94, member slot 108, `nCtors` 77. -/
def specMember : Member :=
  member 49 599 409 ([c 56, c 63, k 1 +ₑ c 132, c 77 +ₑ c 94] ++ digest 171 ++ [c 80])
    []
    [record 49 5 56 7, need 49 226 [c 56, c 63, c 132, c 108, c 91, c 77, c 135, c 144],
      need 49 409 ([c 56, c 63, c 132, c 94] ++ digest 155 ++ [c 97]),
      need 49 410 ([c 56, c 63, c 132, c 77] ++ digest 163 ++ [c 66]),
      need 49 38 [c 80, c 97, c 66, k 0], compressStep 49 155 163 171]
    [natural 49 132, splitAt 49 ((k (-1) +ₑ c 60) +ₑ c 132 *ₑ k (-1)) 153]

/-- `first` 74, block length 71. -/
def specRoot : Member :=
  member 50 600 411 ([c 67, c 74] ++ digest 80 ++ [c 56]) []
    [record 50 5 67 7, need 50 409 ([c 67, c 74, c 71, c 77] ++ digest 80 ++ [c 56])] []

/-! ## The admission row -/

/-- `block` 56, `first` 74, own rank 132. The provider named here starts the
publication chain. -/
def admission : Member :=
  member 51 51 412 ([c 56, c 74, k 0, k 0, k 0] ++ digest 145)
    (eq 51 116 (c 132) :: copies 51 153 137)
    [record 51 5 56 7, need 51 121 [k 0], need 51 59 [k 1, c 56, c 74, c 132],
      scalars 51 [56, 74, 116, 110, 95, 83, 80, 98, 86, 104, 89, 92, 101, 107, 119, 125, 77, 122],
      need 51 408 [c 56, c 74], need 51 411 ([c 56, c 74] ++ digest 137 ++ [c 63]),
      headerCall 51 [k 52, c 110, c 95, c 60, k 0, k 0, k 0, k 0] 145,
      need 51 412 ([c 56, c 74, c 98, c 113, c 101] ++ digest 153)]
    []

/-! ## The address of a published slot

`publish_inductive_member` in `rule/inductive.rs` computes it. The row reads
the public flag of the slot twice, once as zero and once into a column. The
column at `flag + 1` is its complement, and gates the reads of the interface
root. -/

structure Addressing where
  gate : Nat
  slot : Nat
  rank : Nat
  role : F
  i : Swirl.Expr
  j : Swirl.Expr
  flag : Nat
  root : Nat
  interfaces : Nat
  /-- The state after the header of the bound root. The bound root, the mask,
  the state after the address header and the address follow in steps of eight. -/
  state : Nat
  address : Nat

def Addressing.open_ (x : Addressing) : Swirl.Expr := c x.gate *ₑ c (x.flag + 1)

def Addressing.zeros (x : Addressing) : List Swirl.Expr :=
  on x.gate ((k 1 +ₑ c x.flag *ₑ k (-1)) -ₑ c (x.flag + 1)) ::
    ((List.range 8).map fun n => on x.gate
      (c x.flag *ₑ (c (x.root + n) +ₑ c (x.state + 8 + n) *ₑ k (-1)) -ₑ c (x.state + 16 + n))) ++
    copies x.gate (x.state + 32) x.address

/-- The bound root starts with the setup state of its header. -/
def Addressing.seed (x : Addressing) : Interaction :=
  ⟨2, (Limbs.params 272).exprs ++ digest x.root ++
    (List.range 8).map (fun n => .param (273 + 2 * n) +ₑ c (x.state + n)), x.open_, 1⟩

def Addressing.bind (x : Addressing) : Interaction :=
  { compressStep x.gate x.state x.interfaces (x.state + 8) with count := x.open_ }

def Addressing.last (x : Addressing) : Interaction :=
  ⟨2, digest (x.state + 24) ++
    (List.range 8).map (fun n => c (x.state + 8 + n) +ₑ c (x.state + 16 + n)) ++
    (List.range 8).map (fun n => c (x.state + 24 + n) *ₑ k (-1) +ₑ c (x.state + 32 + n)), c x.gate, 1⟩

def Addressing.reads (x : Addressing) : List Interaction :=
  [need x.gate 127 [c x.slot, k 0], need x.gate 127 [c x.slot, c x.flag],
    ⟨139, c x.rank :: digest x.interfaces, x.open_, 1⟩, x.seed, x.bind,
    headerCall x.gate addressExpr![k 54, k x.role, x.i, x.j] (x.state + 24), x.last]

def recAddress : Addressing := ⟨52, 184, 236, 2, c 121, k 0, 357, 241, 359, 367, 200⟩
def indAddress : Addressing := ⟨52, 74, 236, 0, c 121, k 0, 482, 241, 359, 484, 90⟩
def auxAddress : Addressing := ⟨53, 176, 234, 2, c 110, k 0, 350, 239, 352, 360, 192⟩
def ctorAddress : Addressing := ⟨54, 74, 258, 1, c 128, c 134, 389, 263, 391, 399, 90⟩

/-! ## The publication rows -/

/-- `np-seal-publish-type` at member `i` 121 of the block at 67. The inductive
type's slot is 74 and the recursor's slot is 184. The provider named here
continues bus 412. -/
def publishType : Member :=
  member 52 52 412 ([c 67, c 118, k 1 +ₑ c 121, c 160 +ₑ c 181, c 181 +ₑ c 233] ++ digest 272)
    ([eq 52 236 (c 163), eq 52 110 (k 3), eq 52 111 (c 74), eq 52 185 (k 6), eq 52 186 (c 130 +ₑ c 157),
      eq 52 191 (c 236), on 52 (c 189), eq 52 75 (k 4), eq 52 76 (c 157), eq 52 81 (c 236),
      on 52 (c 79)] ++ (recAddress.zeros ++ indAddress.zeros))
    ([record 52 5 67 7, record 52 7 74 24, record 52 7 184 24, record 52 3 109 9,
      scalars 52 [67, 118, 163, 157, 142, 130, 127, 145, 133, 151, 136, 139, 148, 154, 220, 226, 124, 223],
      need 52 411 ([c 67, c 118] ++ digest 241 ++ [c 56]), need 52 8 [c 67, c 121, c 109],
      need 52 228 [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169],
      need 52 412 ([c 67, c 118, c 121, c 160, c 233] ++ digest 256),
      need 52 410 ([c 67, c 118, c 121, c 181] ++ digest 264 ++ [c 98]),
      need 52 75 ([c 67, c 74] ++ digest 82), need 52 75 ([c 67, c 184] ++ digest 192),
      need 52 413 ([c 67, c 118, c 121, c 181, c 160] ++ digest 321),
      compressStep 52 256 264 272] ++ (recAddress.reads ++ indAddress.reads))
    [natural 52 121, splitAt 52 ((k (-1) +ₑ c 71) +ₑ c 121 *ₑ k (-1)) 249]

/-- `np-seal-publish-aux` at recursor `i` 110. The recursor's slot is 176. -/
def publishAux : Member :=
  member 53 53 412 ([c 67, c 107, k 1 +ₑ c 110, c 149, c 170 +ₑ c 231] ++ digest 254)
    ([eq 53 234 (c 152), eq 53 177 (k 6), eq 53 178 (c 119 +ₑ c 146), eq 53 183 (c 234),
      on 53 (c 181)] ++ auxAddress.zeros)
    ([record 53 5 67 7, record 53 7 176 24,
      scalars 53 [67, 107, 152, 146, 131, 119, 116, 134, 122, 140, 125, 128, 137, 143, 218, 224, 113, 221],
      need 53 411 ([c 67, c 107] ++ digest 239 ++ [c 56]),
      need 53 228 [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158],
      need 53 412 ([c 67, c 107, c 110, c 149, c 231] ++ digest 254),
      need 53 413 ([c 67, c 107, c 110, c 170, c 149] ++ digest 303),
      need 53 75 ([c 67, c 176] ++ digest 184)] ++ auxAddress.reads)
    [natural 53 110, splitAt 53 (c 71 *ₑ k (-1) +ₑ c 110) 247]

/-- `np-seal-publish-ctor` at constructor `j` 134 of member `i` 128. The
constructor's slot is 74 and the recursor's slot is 200. The provider named
here continues bus 413. -/
def publishCtor : Member :=
  member 54 54 413 ([c 67, c 116, c 128, k 1 +ₑ c 134, c 176] ++ digest 330)
    ([eq 54 258 (c 179), eq 54 75 (k 5), eq 54 76 (c 173), eq 54 81 (c 258), on 54 (c 79)] ++
      ctorAddress.zeros)
    ([record 54 5 67 7, record 54 7 74 24, record 54 7 200 24,
      scalars 54 [67, 116, 179, 173, 158, 140, 137, 161, 143, 167, 146, 155, 164, 170, 236, 251, 131, 239],
      need 54 411 ([c 67, c 116] ++ digest 263 ++ [c 56]),
      need 54 228 [c 67, c 116, c 128, c 200, c 194, c 224, c 197, c 227, c 182, c 185],
      need 54 229 [c 67, c 116, c 128, c 134, c 74, c 152, c 242, c 119],
      need 54 227 [c 67, c 116, c 128, c 134, c 74, c 149, c 98, c 107],
      need 54 413 ([c 67, c 116, c 128, c 134, c 176] ++ digest 314),
      need 54 75 ([c 67, c 74] ++ digest 82), need 54 128 [c 242, k 0],
      need 54 28 (c 74 :: digest 273), need 54 29 (c 242 :: digest 282)] ++ ctorAddress.reads)
    [natural 54 128, natural 54 134, splitAt 54 ((k (-1) +ₑ c 71) +ₑ c 128 *ₑ k (-1)) 271]

/-- `np-seal-publish-rule` at rule `j` 116 of recursor `i` 110. The rule's
constructor slot is 74 and the recursor's slot is 179. -/
def publishRule : Member :=
  member 55 55 413 ([c 67, c 98, c 110, k 1 +ₑ c 116, c 155] ++ digest 309)
    [eq 55 237 (c 158)]
    [record 55 5 67 7, record 55 7 74 24, record 55 7 179 24,
      scalars 55 [67, 98, 158, 152, 137, 122, 119, 140, 125, 146, 128, 134, 143, 149, 215, 230, 113, 218],
      need 55 411 ([c 67, c 98] ++ digest 242 ++ [c 56]),
      need 55 228 [c 67, c 98, c 110, c 179, c 173, c 203, c 176, c 206, c 161, c 164],
      need 55 229 [c 67, c 98, c 110, c 116, c 74, c 131, c 221, c 101],
      need 55 413 ([c 67, c 98, c 110, c 116, c 155] ++ digest 293),
      need 55 128 [c 221, k 0], need 55 28 (c 74 :: digest 252), need 55 29 (c 221 :: digest 261)]
    [natural 55 110, natural 55 116, splitAt 55 (c 71 *ₑ k (-1) +ₑ c 110) 250]

/-- The rows of selectors 52 and 53 start bus 413 at a zero rule index. -/
def typeStart : Interaction :=
  ⟨413, [c 67, c 118, c 121, k 0, c 160] ++ digest 313, .neg (c 52), 1⟩

def auxStart : Interaction :=
  ⟨413, [c 67, c 107, c 110, k 0, c 149] ++ digest 295, .neg (c 53), 1⟩

/-! ## The complete check -/

/-- A provider whose multiplicity is zero on other rows. -/
def shared (m : Member) : GroupedExport.Site := ⟨242, m.selector, m.provider, contains m⟩

/-- A provider that a selected row gives exactly once. -/
def single (m : Member) (it : Interaction) : GroupedExport.Site := ⟨242, m.selector, it, contains m⟩

def gives (m : Member) : Interaction := ⟨m.bus, m.message, .neg (c m.selector), 1⟩

def outerRows : List Member := [admission, publishType, publishAux]

/-- The anchor that the header row of the block requests. -/
def anchor : Interaction := ⟨402, [c 56, c 74, c 132], .neg (c 51), 1⟩

def innerSites : List GroupedExport.Site :=
  [single publishType typeStart, single publishAux auxStart, single publishCtor (gives publishCtor),
    single publishRule (gives publishRule)]

def sites : List (Nat × List GroupedExport.Site) :=
  [(409, [shared specNil, shared specMember]), (410, [shared specCtorNil, shared specCtorStep]),
    (411, [shared specRoot]), (412, outerRows.map fun m => single m (gives m)), (413, innerSites),
    (402, [single admission anchor])]

def publishers : List Member := [publishType, publishAux, publishCtor, publishRule]

/-- The rank column of each declaration route of AIR 242. -/
def rankOf (route : Route) : Nat :=
  if route.gateCol = 52 then 236 else if route.gateCol = 53 then 234 else 258

/-- A declaration provider of AIR 242 names the slot and the rank of its route. -/
def checkDeclarations (a : Air) : Bool :=
  a.interactions.all fun it => it.bus != 26 ||
    ((Slot.sources 26).filter fun route => route.air == 242).all fun route =>
      !Slot.fits a it route || it.message == [c route.occurrence, c (rankOf route)]

def checkInventory (key : OracleCircuit) : Bool :=
  (sites.all fun (bus, listed) => GroupedExport.checkBus bus listed key) &&
  (key.circuit.airs.all fun a => a.id != 242 || (publishers.all (contains · a) && checkDeclarations a)) &&
  Header.checkInventory key && Privacy.checkInventory key

end VLean.K.Nested.Publication
