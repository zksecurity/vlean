/- One ideal width-16 permutation for the entire execution. Only the prover
can query it backwards or draw private randomness. See docs/hashing.md §§1–2. -/
import Spec.Swirl.Expr
import VCVio.OracleComp.Constructions.SampleableType.Basic

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

abbrev Digest := Vector F 8
abbrev Block := Digest × Digest
abbrev forwardSpec := Block →ₒ Block

inductive Request where
  | forward (x : Block)
  | inverse (y : Block)

abbrev proverSpec := unifSpec + (Request →ₒ Block)

/-- The handler remembers distinct exposed pairs, identified by forward input.
A repeated query or the reverse of an exposed pair adds nothing. -/
abbrev Run := StateT (Finset Block) ProbComp

def forward (p : Equiv.Perm Block) : QueryImpl forwardSpec Run := fun x => do
  modify (insert x)
  return p x

def proverOracle (p : Equiv.Perm Block) : QueryImpl proverSpec Run
  | .inl n => liftM (ProbComp.uniformFin n)
  | .inr (.forward x) => forward p x
  | .inr (.inverse y) => do
    let x := p.symm y
    modify (insert x)
    return x

/-- A compression bus lookup exposes only the first eight raw output limbs. -/
def raw (x : Block) : OracleComp forwardSpec Digest :=
  do return (← HasQuery.query (spec := forwardSpec) x).1

/-- Application hashing adds the left half back, limb by limb in BabyBear. -/
def compress (left right : Digest) : OracleComp forwardSpec Digest := do
  return Vector.zipWith (· + ·) (← raw (left, right)) left

def zero : Digest := Vector.replicate 8 0

def header (tag : F) (size : F := 0) : OracleComp forwardSpec Digest :=
  compress zero #v[tag, size, 0, 0, 0, 0, 0, 0]

end VLean.EndToEnd
