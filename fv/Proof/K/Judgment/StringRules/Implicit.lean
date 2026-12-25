import Proof.K.Judgment.StringRules.Inventory
import Spec.Rules.Environment

/-! The implicit string constants of AIR 233 and their axiom set reads.

Rust: `crates/vlean-circuit/src/rule/string.rs`, `Rule::string_constant`
with `IMPLICIT` set, and `Rule::empty_pin_axioms` of
`crates/vlean-circuit/src/rule.rs`.

A constant that a row introduces without finding it in its subject is
implicit. Its block opens the axiom set of the slot record and compares the
digest with the empty set, whose positive limbs start at parameter 352. The
rows `string-list-nil`, `string-list-cons` and `string-expand` have six such
blocks. The head `String.ofList` of the right side of `defeq-string` is
explicit and has no axiom set read. The expansion that the same row requests
does have one, at the same address.

`checkAxioms` is separate from `checkInventory`. Only the interpretation with
masked addresses uses it. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl
open Core (StringPin)
open LevelNorm (Member eq need)
local notation "c" => Swirl.Expr.cur

namespace Constant

/-- The axiom set identifier in the slot record. -/
def ax (q : Constant) : Nat := q.stored + 5

/-- The first limb of the digest of the axiom set. The length and the open
flag of the set are in the two columns before it. -/
def digest (q : Constant) : Nat := q.stored + 25

/-- The read of the axiom set of the slot. -/
def axiomRead (q : Constant) (sel : Nat) : Interaction :=
  need sel 34 (c q.ax :: c (q.stored + 23) :: c (q.stored + 24) :: (List.range' q.digest 8).map c)

/-- The digest is the digest of the empty set. -/
def axiomZeros (q : Constant) (sel : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => eq sel (q.digest + i) (.param (352 + 2 * i))

end Constant

/-- The implicit constants of the member at a selector. -/
def implicit : Nat → List (Constant × StringPin)
  | 0 => [(nilHead, .listNil), (nilChar, .charType)]
  | 1 => [(consHead, .listCons), (consChar, .charType), (consOfNat, .charOfNat)]
  | 2 => [(expandHead, .ofList)]
  | _ => []

/-- A member together with the axiom set reads of its implicit constants. -/
def withAxioms (m : Member) : Member :=
  { m with
    zeros := m.zeros ++ (implicit m.selector).flatMap fun p => p.1.axiomZeros m.selector
    reads := m.reads ++ (implicit m.selector).map fun p => p.1.axiomRead m.selector }

/-- The providers of StringList and StringExpansion read the empty axiom set
of each implicit constant. -/
def checkAxioms (key : OracleCircuit) : Bool :=
  Normal.checkBus key 116 ([listNil, listCons].map withAxioms) &&
    Normal.checkBus key 117 ([expand].map withAxioms)

-- The implicit blocks are the blocks that lay out an axiom set.
#guard (List.range 6).all fun sel => (implicit sel).all fun p => p.1.axioms
#guard !defeqHead.axioms && defeqHead.pin == expandHead.pin

end VLean.K.Judgment.StringRules
