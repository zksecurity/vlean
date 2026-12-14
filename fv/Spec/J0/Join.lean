/-
What a statement of the join layer means, and when a join may output one
from its verified children (DESIGN §§7.1–7.3 and 10.7, docs/hashing.md
§§1–3 and 7). The circuit J0 checks this relation over link children; J
checks the same relation over join children.

A digest is the list of its BabyBear limbs. The circuit checks that each
digest has eight limbs; nothing here depends on that.

Everything is relative to one transcript: the compression calls made in one
execution, each recorded with its two inputs and its output. An accumulator
object is a chain of logged calls that starts from zero, absorbs its tagged
header and then its payload, so every intermediate state is in the
transcript. The tags are those of `vlean_hash::tag`
(crates/vlean-hash/src/lib.rs). No property of the compression function is
assumed: binding of these objects is what the absence of `Bad` in the same
transcript provides.

The layer's AIRs start their hashes from precomputed constants. `Setup.Logged`
lists the setup hash facts that tie those constants to the transcript. The
comparison of the circuit's events and constraints with this relation is
separate work.
-/
import Init

set_option autoImplicit false
namespace VLean.J0

abbrev Digest := List (Fin 2013265921)

/-- One compression call, `out = compress(left, right)` in docs/hashing.md §1. -/
structure Call where
  left : Digest
  right : Digest
  out : Digest
  deriving DecidableEq

abbrev Log := List Call

/-- `ZERO` of docs/hashing.md §1. -/
def zero : Digest := List.replicate 8 0

/-- The header of a tagged object without small fields (docs/hashing.md §2). -/
def header (tag : Fin 2013265921) : Digest := tag :: List.replicate 7 0

/-- Starting from state `state`, absorbing `blocks` in order reaches `out`,
and every call on the way is in the log. -/
inductive Absorb (log : Log) : Digest → List Digest → Digest → Prop where
  | done {state : Digest} : Absorb log state [] state
  | step {state block next : Digest} {blocks : List Digest} {out : Digest} :
      ⟨state, block, next⟩ ∈ log → Absorb log next blocks out →
      Absorb log state (block :: blocks) out

/-- `out` is the object hash of a header with tag `tag` and the payload
`payload` (docs/hashing.md §2). -/
def Hash (log : Log) (tag : Fin 2013265921) (payload : List Digest) (out : Digest) : Prop :=
  Absorb log zero (header tag :: payload) out

abbrev leafTag : Fin 2013265921 := 82
abbrev nodeTag : Fin 2013265921 := 83
abbrev emptyTag : Fin 2013265921 := 84

/-- `leaf = hash(LEAF; core)`, tag 82. -/
def Leaf (log : Log) (core out : Digest) : Prop := Hash log leafTag [core] out

/-- `node = hash(NODE; left, right)`, tag 83. -/
def Node (log : Log) (left right out : Digest) : Prop := Hash log nodeTag [left, right] out

/-- `E = hash(EMPTY; )`, tag 84. -/
def Empty (log : Log) (out : Digest) : Prop := Hash log emptyTag [] out

/-- The logged events that break the unique decoding of a chain from zero:
a call whose output is zero, or two calls with different inputs and the
same output. -/
def Bad (log : Log) : Prop :=
  (∃ c ∈ log, c.out = zero) ∨
  ∃ c ∈ log, ∃ d ∈ log, c.out = d.out ∧ (c.left ≠ d.left ∨ c.right ≠ d.right)

/-- One level of an opening, read from the leaf upwards. `dir = false` puts
the running digest on the left of `sibling`, `dir = true` on its right, as the
direction bit of DESIGN §7.1. -/
structure Step where
  dir : Bool
  sibling : Digest
  deriving DecidableEq

abbrev Path := List Step

/-- Folding `start` along `path` gives `root`, with every node in the log. -/
inductive Fold (log : Log) : Digest → Path → Digest → Prop where
  | done {x : Digest} : Fold log x [] x
  | left {x sibling parent : Digest} {path : Path} {root : Digest} :
      Node log x sibling parent → Fold log parent path root →
      Fold log x (⟨false, sibling⟩ :: path) root
  | right {x sibling parent : Digest} {path : Path} {root : Digest} :
      Node log sibling x parent → Fold log parent path root →
      Fold log x (⟨true, sibling⟩ :: path) root

/-- `core` is under `root`: some typed opening of its leaf ends at `root`
(DESIGN §7.1). -/
def Under (log : Log) (core root : Digest) : Prop :=
  ∃ leaf path, Leaf log core leaf ∧ Fold log leaf path root

/-- Every core under `root` satisfies `valid`. -/
def Good (log : Log) (valid : Digest → Prop) (root : Digest) : Prop :=
  ∀ core, Under log core root → valid core

/-- The public statement of a link or join, `before → after`. -/
structure Roots where
  before : Digest
  after : Digest
  deriving DecidableEq

/-- The meaning of a statement: if every core under `before` is valid, so is
every core under `after`. -/
def Holds (log : Log) (valid : Digest → Prop) (roots : Roots) : Prop :=
  Good log valid roots.before → Good log valid roots.after

/-- An item tree over `source` with root `root` (rule Rearrange of DESIGN
§7.3, AIR 44 of §10.7). Each item is `E` or a digest that folds to `source`;
inner nodes are `node`. -/
inductive Rearrange (log : Log) (source : Digest) : Digest → Prop where
  | empty {root : Digest} : Empty log root → Rearrange log source root
  | opened {root : Digest} {path : Path} : Fold log root path source → Rearrange log source root
  | node {left right root : Digest} :
      Rearrange log source left → Rearrange log source right → Node log left right root →
      Rearrange log source root

/-- A join outputs `out` from the statements of its verified children, listed
in proof index order (DESIGN §10.7, AIR 1). -/
inductive ValidJoin (log : Log) : List Roots → Roots → Prop where
  /-- Unary Replace: one path folds the child's `before` to `d` and its
  `after` to `f`. The empty path is the lift. -/
  | replace {child : Roots} {path : Path} {d f : Digest} :
      Fold log child.before path d → Fold log child.after path f →
      ValidJoin log [child] ⟨d, f⟩
  /-- Binary Replace. Proof 0 is the edited tree C → D, proof 1 the
  replacement A → B. One path folds A to D and B to `f`. -/
  | replace2 {edited replacement : Roots} {path : Path} {f : Digest} :
      Fold log replacement.before path edited.after → Fold log replacement.after path f →
      ValidJoin log [edited, replacement] ⟨edited.before, f⟩
  /-- Rearrange the `after` root of a single child. -/
  | rearrange {child : Roots} {root : Digest} :
      Rearrange log child.after root → ValidJoin log [child] ⟨child.before, root⟩

/-- Constants that the join AIRs use in place of hashing from zero: the state
after the NODE header, from which every `node` continues, and `E`. -/
structure Setup where
  node : Digest
  empty : Digest
  deriving DecidableEq

/-- The setup hash facts: both constants are logged compressions of their
header from zero. -/
def Setup.Logged (setup : Setup) (log : Log) : Prop :=
  ⟨zero, header nodeTag, setup.node⟩ ∈ log ∧ ⟨zero, header emptyTag, setup.empty⟩ ∈ log

end VLean.J0
