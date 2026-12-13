/-
The end-to-end soundness goal for one requested theorem, starting at the
empty accumulator. This file defines a proposition. It supplies neither an
implementation of the local circuit checks nor a proof of the proposition.

Assume recursive knowledge extraction. The adversary supplies the entire
finite tree of local witnesses, with the circuit at every position fixed by
the layer. Ideal recursive verification checks that the public values read
by a parent are exactly those of its children. Idealize Poseidon2 by one
uniform random permutation shared by setup, prover and verifier.

The consumer fixes the claim before sampling. The model in the conclusion
mentions only the requested theorem and its statement dependencies, even
when the proof uses auxiliary definitions or spans many batches. This is
joint satisfiability. In particular, different models can interpret an
opaque constant differently. The consumer audits the intended meaning.
-/
import ConLeche.IsModel

set_option autoImplicit false
namespace VLean.EndToEnd
universe u

/-- An axiom permission includes the definitions on which its type depends. -/
structure Permission where
  context : List ConLeche.Declaration
  header : ConLeche.ConstantVal
  deriving DecidableEq

/-- Input contract for the goal, to be audited independently of the verifier.
Use closed, unambiguous kernel syntax with positional universe parameters.
The fresh theorem header carries no proof. Its context is exactly the
transitive closure under addressed dependencies and required pins, including
opaque bodies and only the headers of theorem dependencies.

Permissions may select any subset of the canonical propext, Classical.choice
and Quot.sound records with their exact prerequisites. Every axiom in the
context must be permitted. Unused permissions add nothing to the context. -/
structure Claim where
  context : List ConLeche.Declaration
  target : ConLeche.ConstantVal
  allowed : List Permission

def HasModel (V : Type _) [ConLeche.SetTheory V] (c : Claim) : Prop :=
  ∃ model, ConLeche.IsModel V model
    (· ∈ ConLeche.ConstantInfo.thmInfo c.target :: ConLeche.constantsOf c.context)

/- Identify eight canonical BabyBear limbs with their base-p index. -/
def N : Nat := 2013265921 ^ 8
abbrev Digest := Fin N
abbrev Block := Digest × Digest

/-- A deterministic adaptive computation. Fixing arbitrary independent
prover coins gives such a computation. The continuation sees only the reply. -/
inductive Oracle (α : Type) where
  | done (a : α)
  | ask (inverse : Bool) (x : Block) (next : Block → Oracle α)

def Oracle.bind {α β : Type} (m : Oracle α) (f : α → Oracle β) : Oracle β :=
  match m with
  | .done a => f a
  | .ask inv x next => .ask inv x fun y => (next y).bind f

instance : Monad Oracle where
  pure := .done
  bind := Oracle.bind

abbrev Log := List (Block × Block)

/-- Lazy sampling without replacement. Store pairs in forward orientation.
Only a fresh pair costs budget. Exceeding the budget aborts with no win.
This finite sum is a mathematical definition, never meant to be evaluated. -/
noncomputable def probability (m : Oracle Bool) (remaining : Nat) (log : Log) : Rat :=
  match m with
  | .done b => if b then 1 else 0
  | .ask inv x next =>
    let table := if inv then log.map Prod.swap else log
    match table.lookup x with
    | some y => probability (next y) remaining log
    | none =>
      match remaining with
      | 0 => 0
      | q + 1 =>
        let ds := List.finRange N
        let fresh := (ds.flatMap fun a => ds.map fun b => (a, b)).filter fun y =>
          !(table.any fun pair => pair.2 == y)
        (fresh.map fun y =>
          probability (next y) q ((if inv then (y, x) else (x, y)) :: log)).sum /
          (fresh.length : Rat)

structure Roots where
  before : Digest
  after : Digest
  deriving DecidableEq

structure Batch where
  imports : Digest
  exports : Digest
  deriving DecidableEq

inductive Layer where
  | link | first | recursive

/-- J0 checks L. J checks either J0 or J. Both children use the same key. -/
inductive Edge : Layer → Layer → Type where
  | first : Edge .link .first
  | lift : Edge .first .recursive
  | recurse : Edge .recursive .recursive

/-- Each child claim is stored separately from that child's actual output.
A Link has exactly one K child. The two witnesses there belong to L and K. -/
inductive Tree (W : Type) : Layer → Type where
  | link (out : Roots) (w : W) (claim actual : Batch) (kernel : W) : Tree W .link
  | unary {c p} (edge : Edge c p) (out : Roots) (w : W)
      (claim : Roots) (child : Tree W c) : Tree W p
  | binary {c p} (edge : Edge c p) (out : Roots) (w : W)
      (left right : Roots) (a b : Tree W c) : Tree W p

structure Opening where
  bound : List Permission
  /-- From leaf to root. True means the current digest is on the right. -/
  path : List (Bool × Digest)

/-- Only a join can be the final proof. -/
inductive Final (W : Type) where
  | first (tree : Tree W .first)
  | recursive (tree : Tree W .recursive)

structure Answer (W : Type) where
  proof : Final W
  root : Digest
  opening : Opening

/-- Parameters to instantiate with the pinned circuits and consumer encodings.
Each local check enforces all its own AIRs, buses and shape bounds, with the
listed child claims as its only verified inputs. Setup computes all pins and
precomputed hashes through the oracle. Failure aborts without resampling.
All application hashes use the feed-forward compression and zero-initialized
chains of docs/hashing.md, including the accumulator leaf and node below. -/
structure System (W Public : Type) where
  setup : Oracle (Option Public)
  empty : Public → Digest
  kernel : Public → Batch → W → Oracle Bool
  link : Public → Roots → W → Batch → Oracle Bool
  unary : {c p : Layer} → Edge c p → Public → Roots → W → Roots → Oracle Bool
  binary : {c p : Layer} → Edge c p → Public → Roots → W → Roots → Roots → Oracle Bool
  /-- Compute the statement address and interface from the consumer's input,
  and the canonical axiom-set digest from the selected permissions. Reject
  duplicates. Return the tagged accumulator leaf of the resulting core. -/
  leaf : Public → Claim → List Permission → Oracle (Option Digest)
  node : Public → Digest → Digest → Oracle Digest

variable {W Public : Type}

def visit (s : System W Public) (pub : Public) {l : Layer} :
    Roots → Tree W l → Oracle Bool
  | expected, .link out w claim actual kw => do
    unless expected == out && claim == actual do return false
    unless ← s.link pub out w claim do return false
    s.kernel pub actual kw
  | expected, .unary edge out w claim child => do
    unless expected == out do return false
    unless ← s.unary edge pub out w claim do return false
    visit s pub claim child
  | expected, .binary edge out w left right a b => do
    unless expected == out do return false
    unless ← s.binary edge pub out w left right do return false
    unless ← visit s pub left a do return false
    visit s pub right b

def verify (s : System W Public) (pub : Public) (c : Claim) (a : Answer W) :
    Oracle Bool := do
  let expected := Roots.mk (s.empty pub) a.root
  let ok ← match a.proof with
    | .first t => visit s pub expected t
    | .recursive t => visit s pub expected t
  unless ok do return false
  unless a.opening.bound.all (fun ax => c.allowed.contains ax) do return false
  let some leaf ← s.leaf pub c a.opening.bound | return false
  let root ← a.opening.path.foldlM (fun x (right, sibling) =>
    if right then s.node pub sibling x else s.node pub x sibling) leaf
  return root == a.root

def experiment (s : System W Public) (c : Claim)
    (prover : Public → Oracle (Answer W)) : Oracle Bool := do
  let some pub ← s.setup | return false
  let a ← prover pub
  verify s pub c a

/-- Proposed bound for a repeated compression output or a return to zero.
At i exposed pairs, all prior outputs (including headers and intermediate
states) and zero give at most i + 1 targets. Feed-forward leaves at most N
hits per target in either direction. Showing that every unsound acceptance
forces one of these events is part of the goal. -/
def errorBound (q : Nat) : Rat :=
  min 1 (((List.range q).map fun i =>
    (((i + 1) * N : Nat) : Rat) / ((N * N - i : Nat) : Rat)).sum)

/-- Headline goal for a fixed implementation and a consumer-audited claim.
The intended theorem covers every input meeting the contract on Claim.
If the requested theorem and its dependencies have no simultaneous model
in a given set-theoretic universe, acceptance is rare. The budget counts
distinct permutation pairs across the whole run, including setup and all
recursive checks. The prover may depend on the claim. This places no lower
bound on honest acceptance. -/
def Soundness (s : System W Public) (c : Claim) : Prop :=
  ∀ (V : Type u) [ConLeche.SetTheory V],
    ¬ HasModel V c →
    ∀ (prover : Public → Oracle (Answer W)) (q : Nat), q ≤ N * N →
      probability (experiment s c prover) q [] ≤ errorBound q

end VLean.EndToEnd
