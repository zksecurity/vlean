/-
The interface of the J0 slice to the recursive verifier and Poseidon.
The inputs describe the claims exposed by the recursive verifier, in proof
index order. In particular the children's key values are inputs to check.
See crates/vlean-join/src/air.rs and the shared registers in Generated.lean.
-/
import Proof.J0.Reference.Join
import Proof.J0.Reference.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

def Setup.params (s : Setup) : Array F := (s.node ++ s.empty).toArray
def Setup.Sized (s : Setup) : Prop := s.node.length = 8 ∧ s.empty.length = 8

structure Pins where
  kernelCache : Digest
  kernelPre : Digest
  linkCache : Digest
  linkPre : Digest

def Pins.Sized (p : Pins) : Prop :=
  p.kernelCache.length = 8 ∧ p.kernelPre.length = 8 ∧
  p.linkCache.length = 8 ∧ p.linkPre.length = 8

/-- The expected public key profile of J0, supplied by its consumer. The
consumer also checks the J0 key and the cached commitment of the link key. -/
def Pins.profile (p : Pins) : List F :=
  [1] ++ p.kernelCache ++ p.kernelPre ++ p.linkCache ++ p.linkPre ++ List.replicate 33 0

def Roots.values (r : Roots) : List F := r.before ++ r.after
def Roots.Sized (r : Roots) : Prop := r.before.length = 8 ∧ r.after.length = 8

structure Child where
  keyValues : List F
  roots : Roots
  cache : Digest
  preHash : Digest

def Child.Sized (c : Child) : Prop :=
  c.keyValues.length = 66 ∧ c.roots.Sized ∧ c.cache.length = 8 ∧ c.preHash.length = 8

/-- A link proof exposes the kernel key as its cached commitment and its
own VK pre-hash. Its unused public key slots must all be zero. -/
def Authenticated (p : Pins) (c : Child) : Prop :=
  c.keyValues = [0] ++ p.kernelCache ++ p.kernelPre ++ List.replicate 49 0 ∧
  c.cache = p.kernelCache ∧ c.preHash = p.linkPre

def publicValues (p : Pins) (out : Roots) : List (Array F) :=
  [p.profile.toArray, out.values.toArray] ++ List.replicate 43 #[]

def pvEvents (slot air : F) (xs : List F) : List Event :=
  xs.zipIdx.map fun (v, i) => ((15, [slot, air, Swirl.ofNat i, v]), 1)

def Child.events (c : Child) (slot : F) : List Event :=
  pvEvents slot 0 c.keyValues ++ pvEvents slot 1 c.roots.values ++
    [((35, [slot, 3, 0, 0] ++ c.cache), 1), ((36, slot :: c.preHash), 1)]

def childEvents (a : Child) (b : Option Child) : List Event :=
  a.events 0 ++ (b.toList.flatMap fun c => c.events 1)

/-- AIR 20 sends a second copy of each public value. The pinned link DAG in
AIR 3 has one evaluator read per position, with a value chosen by the witness. -/
def evaluatorEvents (a : Child) (b : Option Child) (read : F → F → F → F) : List Event :=
  (childEvents a b).flatMap fun e =>
    match e.1 with
    | (15, [i, air, j, _]) => [e, ((15, [i, air, j, read i air j]), -1)]
    | _ => []

/-- The remaining shared events of the omitted AIRs. Requests can carry
arbitrary messages. A compression provider reports the first eight raw
permutation outputs. The log records the result after adding the left input. -/
def StockEvent (log : Log) (e : Event) : Prop :=
  (e.2 = 1 ∧ e.1.1 ∈ [17, 18, 2]) ∨
  (∃ c ∈ log, c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
    e.1 = (2, c.left ++ c.right ++ List.zipWith (· - ·) c.out c.left))

/-- The recursive verifier supplies the net public values after internal
uses, plus its own lookups. Even giving every register of every AIR the
maximum height, the VK has fewer than 1024 × 2^19 event slots. -/
def Accepted (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) : Prop :=
  s.Sized ∧ p.Sized ∧ a.Sized ∧ (∀ c ∈ b, c.Sized) ∧ out.Sized ∧
  stock.length ≤ 1024 * 2^19 ∧ (∀ e ∈ stock, StockEvent log e) ∧
  Sat Generated.circuit s.params (publicValues p out) heights witness (childEvents a b ++ stock)

end VLean.J0
