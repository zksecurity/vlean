import Proof.J0.AddressHeader
import Proof.K.Expressions.Digest
import Proof.K.Expressions.Reading
import Proof.K.Arrays.Expressions
import Spec.Rules.Families.RecursiveDirect

/-! The constructor loop of a direct declaration, as the admission rows
`adm-direct` and `adm-direct-prop` use it. The loop consists of the rows
`direct-start`, `direct-nullary`, `direct-unary`, `direct-field` and
`ctor-field` of AIR 214, which pass a cursor over the recursor's type on
bus 51. This file only states what a finished loop has to say. The
admission theorems take `ReadsLoop` as a premise at the one request that
the admission row makes.

The statement stays on the level of the rows: which slots were read, how
the stored terms are built, and which `DirectRuleCheck` requests were made.
The equations of the constructors are not part of it. They come from the
rows on bus 151, in `Proof.K.Family.Direct.Rules`.

Rust: `crates/vlean-circuit/src/rule/inductive.rs`, `Rule::direct_start`,
`Rule::direct_step` and `Rule::ctor_field`. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families Expressions

/-- The values that an admission row shares with the loop. The first group
is the message of bus 51. The second group is read from the two slots. -/
structure Site where
  former : F
  recursor : F
  ctors : F
  levels : F
  recHead : F
  major : F
  prop : F
  hashK : F
  rules : F
  result : F
  recursive : F
  spec : Digest
  chain : Digest
  universes : F
  formerType : F
  formerRest : List F
  arity : F
  recursorType : F
  recursorRest : List F
  /-- The rank of the declaration, which is the last rank of its span. -/
  last : F

/-- The end of the loop: every constructor and every rule is consumed, and
the cursor is the result of the recursor's type. -/
def Site.message (s : Site) : List F :=
  [s.former, s.recursor, s.ctors, s.levels, s.recHead, s.major, s.prop, s.hashK,
    s.ctors, s.rules, s.result, s.recursive] ++ s.spec ++ s.chain

/-- The three unit requests of the admission row about the loop. The two
unnamed columns of each slot are its value, which the row disables, and its
axiom set. -/
structure Site.Requested (s : Site) (events : List Event) : Prop where
  loop : ((51, s.message), (1 : F)) ∈ events
  former : ∃ value ax, ((7, s.former :: 4 :: s.universes :: s.formerType :: value :: 0 :: ax ::
    s.last :: s.formerRest), (1 : F)) ∈ events
  recursor : ∃ value ax, ((7, s.recursor :: 6 :: s.arity :: s.recursorType :: value :: 0 :: ax ::
    s.last :: s.recursorRest), (1 : F)) ∈ events

/-- The three constructor forms. A field constructor has the domain of its
field and the domain at the recursor's universe parameters. -/
inductive Form where
  | nullary
  | recursive
  | field (domain shifted : F)

/-- What one step of the loop reads: the constructor's slot, the constant
`entry` that denotes the constructor at the recursor's universe parameters,
and the right-hand side of its equation. -/
structure Record where
  id : F
  type : F
  value : F
  ax : F
  name : Digest
  address : Digest
  entry : F
  rhs : F
  form : Form

def Form.numFields : Form → Nat
  | .nullary => 0
  | _ => 1

def Form.isRecursive : Form → Bool
  | .recursive => true
  | _ => false

/-- The constructor's type over the inductive type `head`. -/
def Form.type (read : F → VLean.Expr) (head : VLean.Expr) : Form → VLean.Expr
  | .nullary => head
  | .recursive => .pi head head
  | .field domain _ => .pi (read domain) head

/-- The minor premise at the cursor. -/
def Form.minor (read : F → VLean.Expr) (major entry : VLean.Expr) (j : Nat) : Form → VLean.Expr
  | .nullary => directMinor entry j none
  | .recursive => directRecursiveMinor major entry j
  | .field _ shifted => directMinor entry j (some (read shifted))

/-- The right-hand side below the motive and the minor premises. -/
def Form.body (read : F → VLean.Expr) (major recHead : VLean.Expr) (n j : Nat) : Form → VLean.Expr
  | .nullary => directMinorBody n j none
  | .recursive => directRecursiveBody major recHead n j
  | .field _ shifted => directMinorBody n j (some (read shifted))

/-- The checks on the domain of a nonrecursive field. The context has the
columns of the block and none of its types, since `ctor-field` runs below
the first rank of the span. The form does not occur when the type is a
proposition. -/
structure FieldCheck (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (s : Site) (domain shifted : F) : Prop where
  large : s.prop = 0
  closed : Closed s.universes.val (readExpr d traces domain)
  independent : Occurs (readExpr d traces domain) [.const (d.slot s.former) []] false
  sorted : ∀ l, readExpr d traces s.formerType = .sort l →
    Pos l ∧ ∃ u, HasSort Γ (readExpr d traces domain) u ∧ Leq u l
  bare : Strips annotations (readExpr d traces domain) (readExpr d traces domain)
  shift : ∀ us, readExpr d traces s.major = .const (d.slot s.former) us →
    LInst (readExpr d traces domain) us (readExpr d traces shifted)

/-- The step for constructor `j` of `n`, whose minor premise is `minor`. -/
structure Step (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) (log : Log) (s : Site) (n j : Nat)
    (c : Record) (minor : VLean.Expr) : Prop where
  slot : ((7, c.id :: 5 :: s.universes :: c.type :: c.value :: 0 :: c.ax :: s.last ::
    (c.name ++ c.address)), (1 : F)) ∈ events
  isPublic : ((127, [c.id, 0]), (1 : F)) ∈ events
  nameWidth : c.name.length = 8
  /-- The address has the constructor role and the ordinal in its header. -/
  address : ∃ ordinal : F, ∃ payload, ordinal.val = j ∧
    Absorb log zero [address![54, 1, 0, ordinal], payload] c.address
  type : readExpr d traces c.type = c.form.type (readExpr d traces)
    (.const (d.slot s.former) (d.readLevels s.levels))
  entry : ∀ us, readExpr d traces s.major = .const (d.slot s.former) us →
    readExpr d traces c.entry = .const (d.slot c.id) us
  minor : minor = c.form.minor (readExpr d traces) (readExpr d traces s.major)
    (readExpr d traces c.entry) j
  body : LamPrefix (readExpr d traces s.recursorType) (readExpr d traces c.rhs) (n + 1)
    (c.form.body (readExpr d traces) (readExpr d traces s.major) (readExpr d traces s.recHead) n j)
  field : ∀ domain shifted, c.form = .field domain shifted →
    FieldCheck annotations Γ d traces s domain shifted
  /-- The request on bus 151 for the constructor's equation. -/
  rule : ∃ count fields : F, count.val = n ∧ fields.val = c.form.numFields ∧
    ((151, [s.recHead, c.entry, c.rhs, count, fields, s.last]), (1 : F)) ∈ events

/-- A finished loop over the constructors `cs`. The list of minor premises is
the telescope of the recursor's type between the motive and the result. -/
structure Loop (annotations : Nat → Option Nat) (Γ : Context) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) (log : Log) (s : Site)
    (cs : List Record) (minors : List VLean.Expr) : Prop where
  entries : Arrays.readArray d traces s.ctors = cs.map fun c => readExpr d traces c.entry
  minorCount : minors.length = cs.length
  telescope : ∃ motive, readExpr d traces s.recursorType =
    .pi motive (minors.foldr VLean.Expr.pi (readExpr d traces s.result))
  recursive : s.recursive = if cs.any (·.form.isRecursive) then 1 else 0
  step : ∀ j c minor, cs[j]? = some c → minors[j]? = some minor →
    Step annotations Γ d traces events log s cs.length j c minor

/-- The premise on the constructor loop: the unit request that ends the loop
of an admission row has a finished loop behind it. `Γ cs` is the context of
the declaration with the constructors `cs` before any of its types is
available. -/
def ReadsLoop (annotations : Nat → Option Nat) (Γ : List Record → Context) (d : Decoders)
    (traces : List (Option Trace)) (events : List Event) (log : Log) (s : Site) : Prop :=
  s.Requested events → ∃ cs minors, Loop annotations (Γ cs) d traces events log s cs minors

end VLean.K.Family.Direct
