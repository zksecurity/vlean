/-
Ideal recursive verification, after extraction (DESIGN §§5.3, 10.7, 10.12).
We assume the fixed child frame, presence, slot order and transcript-bound
public values, cache and pre-hash. Within that frame we assume the parent's
actual DAG cache together with the child's pre-hash binds the verification
key. Only a matching pair entitles us to a SWIRL witness for a pinned key.
A different pair can certify arbitrary outputs of the same shape. Rejecting
such a substitution is the job of the AIRs and the native root check.

We idealize the verifier's net public-value sends for every child, including
Tree.other. The frame alone does not justify canceling internal evaluator
reads. A concrete reduction using the pinned DAG's read counts must first
authenticate the parent's cache, starting at the native root.

Every circuit uses the ideal permutation in place of Poseidon2. This game
does not model a proof transcript, commitment binding error or extraction error.
-/
import Spec.EndToEnd.Circuit

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

/-- Kernel, link, join over links, and recursive join. -/
inductive Kind where
  | K | L | J0 | J
  deriving DecidableEq

structure Pin where
  cache : Digest
  preHash : Digest

/-- The application supplies a separate export for each verification key. -/
structure Circuits where
  kernel : OracleCircuit
  link : RecursiveCircuit
  firstJoin : RecursiveCircuit
  join : RecursiveCircuit

def Circuits.parentCircuit (cs : Circuits) : Kind → Option RecursiveCircuit
  | .K => none
  | .L => some cs.link
  | .J0 => some cs.firstJoin
  | .J => some cs.join

def Circuits.get (cs : Circuits) (key : Kind) : OracleCircuit :=
  match cs.parentCircuit key with
  | none => cs.kernel
  | some c => c.toOracleCircuit

structure Setup where
  pin : Kind → Pin
  params : Kind → Array F

structure Public where
  setup : Setup
  node : Digest
  empty : Digest

/-- A checked witness uses the indicated VK. For an unrecognized VK
the prover supplies the transcript pre-hash and need not provide a witness. -/
inductive Source where
  | checked (key : Kind)
  | other (preHash : Digest)

structure Export where
  source : Source
  /-- Actual commitment to the DAG used to check this node's children. -/
  cache : Option Digest
  publicValues : List (Array F)

def Source.preHash (s : Setup) : Source → Digest
  | .checked k => (s.pin k).preHash
  | .other h => h

/-- All keys consistent with the fixed child frame. The two joins share a frame. -/
def childKeys : Kind → List Kind
  | .K => []
  | .L => [.K]
  | .J0 => [.L]
  | .J => [.J0, .J]

/-- Extraction rule. The same parent cache applies to both children. An
unrecognized child may even use a pinned pre-hash with a different cache.
The frame fixes the possible public values. The parent's cache port
checks the presence of the child's own cache (DESIGN §§10.7, 10.12). -/
def compatible (cs : Circuits) (s : Setup) (parent : Kind) (cache : Digest)
    (child : Export) : Bool :=
  let keys := childKeys parent
  match child.source with
  | .checked k => keys.contains k && cache == (s.pin k).cache
  | .other h =>
    keys.any (fun k => (cs.get k).circuit.matchesPublicValues child.publicValues) &&
    !(keys.any fun k => cache == (s.pin k).cache && h == (s.pin k).preHash)

def Export.child (s : Setup) (out : Export) : Child :=
  ⟨out.publicValues, out.cache, out.source.preHash s⟩

/-- Unknown keys can occur only below a checked node, never at the root. -/
inductive Tree where
  | other (preHash : Digest) (cache : Option Digest) (values : List (Array F))
  | kernel (w : Witness)
  | unary (key : Kind) (cache : Digest) (w : Witness) (child : Tree)
  | binary (key : Kind) (cache : Digest) (w : Witness) (left right : Tree)

def Tree.nodes : Tree → Nat
  | .other .. | .kernel _ => 1
  | .unary _ _ _ a => 1 + a.nodes
  | .binary _ _ _ a b => 1 + a.nodes + b.nodes

noncomputable def checkParent (cs : Circuits) (pub : Public) (key : Kind)
    (cache : Digest) (w : Witness) (children : List Export) :
    OracleComp forwardSpec (Option Export) := do
  let some c := cs.parentCircuit key | return none
  unless children.all (compatible cs pub.setup key cache) do return none
  let inputs := children.map (fun x => x.child pub.setup)
  unless ← checkRecursive c (pub.setup.params key) inputs w do return none
  return some ⟨.checked key, some cache, w.publicValues⟩

noncomputable def checkTree (cs : Circuits) (pub : Public) :
    Tree → OracleComp forwardSpec (Option Export)
  | .other h cache values => pure (some ⟨.other h, cache, values⟩)
  | .kernel w => do
    unless ← checkCircuit cs.kernel (pub.setup.params .K) w do return none
    return some ⟨.checked .K, none, w.publicValues⟩
  | .unary key cache w a => do
    let some x ← checkTree cs pub a | return none
    checkParent cs pub key cache w [x]
  | .binary key cache w a b => do
    unless key == .J0 || key == .J do return none
    let some x ← checkTree cs pub a | return none
    let some y ← checkTree cs pub b | return none
    checkParent cs pub key cache w [x, y]

end VLean.EndToEnd
