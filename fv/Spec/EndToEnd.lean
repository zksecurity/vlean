/-
Soundness from the empty accumulator, after recursive knowledge extraction.
After seeing public setup and querying the sampled permutation in either
direction, the prover outputs a claim, a finite witness tree and an opening.
It wins if verification accepts within budget and the chosen theorem and
its statement dependencies have no joint model. This is an unproved goal.

Read checkTree in EndToEnd/Tree for the extraction assumptions and SWIRL
checks, and EndToEnd/Oracle for the shared random permutation. The remaining
implementation inputs are listed in System below.
-/
import ConLeche.IsModel
import Spec.EndToEnd.Tree

set_option autoImplicit false
namespace VLean.EndToEnd
open scoped ENNReal
universe u

/-- Each permission denotes the canonical record with its exact prerequisites. -/
inductive Permission where
  | propext | choice | quotSound
  deriving DecidableEq

/-- The prover chooses this entire input, including its permission subset.
The consumer encoder must reject malformed inputs.
Use closed, unambiguous kernel syntax with positional universe parameters.
The fresh theorem header carries no proof. Its context is exactly the
transitive closure under addressed dependencies and required pins, including
opaque bodies and only the headers of theorem dependencies. Extra assumptions
would let an unrelated false header destroy joint satisfiability.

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

/-- The consumer's encoding of the target and the permitted axiom addresses. -/
structure Statement where
  address : Digest
  info : Digest
  allowed : List Digest

/-- Fixed before sampling. Supply the remaining VK data, setup (key pins
and precomputed constants) and the consumer's declaration encoder. The
encoder must reject inputs outside the Claim contract and use docs/hashing.md
for addresses and interfaces. Failure loses, with no resampling. -/
structure System where
  circuits : Circuits
  /-- Given NODE and EMPTY, compute pins and parameters in each export's order.
  Production setup must check matching join frames, byte-identical recursive
  key regeneration and distinct pre-hashes (DESIGN §10.7). -/
  setup : Digest → Digest → OracleComp forwardSpec (Option Setup)
  /-- The theorem address and interface digest. -/
  encode : Claim → OracleComp forwardSpec (Option (Digest × Digest))
  /-- Hash the canonical axiom and its prerequisites. -/
  axiomAddress : Permission → OracleComp forwardSpec Digest

structure Opening where
  bound : List Digest
  /-- From leaf to root. True means the running digest is the right child. -/
  path : List (Bool × Digest)

structure Answer where
  claim : Claim
  tree : Tree
  opening : Opening

abbrev Prover := Public → OracleComp proverSpec Answer

/-- Recompute AXSET, CORE and LEAF, then follow the path using the NODE
header absorbed during setup. Axiom addresses must be strictly increasing
in lexicographic limb order (docs/hashing.md §§6–7). -/
def openRoot (pub : Public) (s : Statement) (o : Opening) :
    OracleComp forwardSpec (Option Digest) := do
  unless o.bound.length ≤ 3 && o.bound.all s.allowed.contains &&
      decide (o.bound.Pairwise fun a b => a.toList < b.toList) do return none
  let ax ← o.bound.foldlM compress (← header 80 (Swirl.ofNat o.bound.length))
  let core ← [s.address, s.info, ax].foldlM compress (← header 81)
  let leaf ← compress (← header 82) core
  let root ← o.path.foldlM (fun x (right, sibling) => do
    let (a, b) := if right then (sibling, x) else (x, sibling)
    compress (← compress pub.node a) b) leaf
  return some root

def Pin.values (p : Pin) : List Swirl.F := p.cache.toList ++ p.preHash.toList

/-- Native verification uses the local join key and independently checks
the actual cache and the advertised 66 limbs (DESIGN §10.7). The three
profiles correspond to J0 over L, J over J0 and J over J. -/
def rootProfile (s : Setup) (out : Export) (profile : Array Swirl.F) : Bool :=
  let kl := (s.pin .K).values ++ (s.pin .L).values
  let klj := kl ++ (s.pin .J0).values
  let matchesChildCache := fun k values =>
    out.cache == some (s.pin k).cache && profile.toList == values
  match out.source with
  | .checked .J0 => matchesChildCache .L ([1] ++ kl ++ List.replicate 33 0)
  | .checked .J =>
    matchesChildCache .J0 ([2] ++ klj ++ [1] ++ List.replicate 16 0) ||
    matchesChildCache .J ([2] ++ klj ++ [2] ++ (s.pin .J).values)
  | _ => false

structure Roots where
  before : Digest
  after : Digest

def Roots.values (r : Roots) : Array Swirl.F := r.before.toArray ++ r.after.toArray

def prepare (sys : System) : OracleComp forwardSpec (Option Public) := do
  let node ← header 83
  let empty ← header 84
  let some setup ← sys.setup node empty | return none
  return some ⟨setup, node, empty⟩

/-- Encode the submitted claim with the consumer's encoder. At the final
join, AIR 0 carries the key profile and AIR 1 both accumulator roots. All
other public vectors are empty (DESIGN §10.7). -/
noncomputable def verify (sys : System) (pub : Public) (a : Answer) :
    OracleComp forwardSpec Bool := do
  let some (address, info) ← sys.encode a.claim | return false
  let allowed ← a.claim.allowed.mapM sys.axiomAddress
  let some out ← checkTree sys.circuits pub a.tree | return false
  let profile :: values :: rest := out.publicValues | return false
  unless rootProfile pub.setup out profile && rest.all Array.isEmpty do return false
  let some root ← openRoot pub ⟨address, info, allowed⟩ a.opening | return false
  return values == (Roots.mk pub.empty root).values

/-- Fix the limits before sampling. Rechecking a subtree charges another
tree occurrence but exposes no new permutation pairs. -/
structure Budget where
  nodes : Nat
  pairs : Nat

/-- All phases share the same permutation and private query log. Only the
prover sees inverse answers. Every failure gives none without resampling. -/
noncomputable def experiment (sys : System) (a : Prover) (b : Budget)
    (p : Equiv.Perm Block) : Run (Option Claim) := do
  let some pub ← simulateQ (forward p) (prepare sys) | return none
  let answer ← simulateQ (proverOracle p) (a pub)
  unless answer.tree.nodes ≤ b.nodes do return none
  unless ← simulateQ (forward p) (verify sys pub answer) do return none
  return some answer.claim

/-- Return exactly the accepted claim, or none. The final budget check
includes setup, prover, claim encoding, circuit providers and opening. -/
noncomputable def game (sys : System) (a : Prover) (b : Budget) : ProbComp (Option Claim) :=
  letI := SampleableType.ofFintype (Equiv.Perm Block)
  do
    let p ← uniformSample (Equiv.Perm Block)
    let (result, seen) ← (experiment sys a b p).run ∅
    return if seen.card ≤ b.pairs then result else none

def N : Nat := 2013265921 ^ 8

/-- Provisional target for a zero or repeated feed-forward digest. At i prior
pairs there are at most i + 1 targets and at most N hits per target in either
direction. It remains to show these events suffice for all layers, including
well-founded decoding in K, and to prove the probability bound. -/
noncomputable def errorBound (q : Nat) : ℝ≥0∞ :=
  min 1 (∑ i ∈ Finset.range (min q (N * N)), ((i + 1) * N : ℝ≥0∞) / ↑(N * N - i))

/-- Adaptive soundness. Measure one event across all possible claims the
prover may choose. Model existence is a property of the accepted output,
never a computation by the verifier. The ideal permutation bound depends
only on distinct pairs. The node cap limits the extracted tree, with no
per-node extraction error here. Always rejecting satisfies this goal. -/
def Soundness (sys : System) : Prop :=
  letI : MeasurableSpace (Option Claim) := ⊤
  ∀ (V : Type u) [ConLeche.SetTheory V] (a : Prover) (b : Budget),
    𝒟[game sys a b] {result | ∃ c, result = some c ∧ ¬ HasModel V c} ≤ errorBound b.pairs

/-- Separate sanity check for the eventual instantiation, never a premise of
soundness. Some satisfiable request can pass with a nontrivial budget. -/
def Nonvacuous (sys : System) : Prop :=
  letI : MeasurableSpace (Option Claim) := ⊤
  ∃ (c : Claim) (a : Prover) (b : Budget),
    (∀ (V : Type u) [ConLeche.SetTheory V], HasModel V c) ∧
    errorBound b.pairs < 1 ∧ 0 < 𝒟[game sys a b] {some c}

end VLean.EndToEnd
