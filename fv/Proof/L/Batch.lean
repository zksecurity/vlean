import Proof.J0.Join

/-! The kernel batch interface of DESIGN §§7.2–7.3 and docs/hashing.md §7. -/

set_option autoImplicit false
namespace VLean.L
open J0

/-- An export core opens either as a tagged CORE or through a tagged export node. -/
inductive ExportUnder (log : Log) (core : Digest) : Digest → Prop where
  | leaf {address info axiomSet : Digest} :
      Hash log 81 [address, info, axiomSet] core → ExportUnder log core core
  | left {left right root : Digest} :
      Hash log 85 [left, right] root → ExportUnder log core left → ExportUnder log core root
  | right {left right root : Digest} :
      Hash log 85 [left, right] root → ExportUnder log core right → ExportUnder log core root

def importsHeader (count : Fin 2013265921) : Digest :=
  87 :: count :: List.replicate 6 0

/-- The counted import fold preserves order and repeated occurrences. -/
def Imports (log : Log) (cores : List Digest) (imports : Digest) : Prop :=
  Absorb log zero (importsHeader (Fin.ofNat _ cores.length) :: cores) imports

/-- The two public digests bind the import assumptions and the export conclusions. -/
def KernelHolds (log : Log) (valid : Digest → Prop) (imports exports : Digest) : Prop :=
  ∀ cores, Imports log cores imports →
    (∀ core ∈ cores, valid core) →
    ∀ core, ExportUnder log core exports → valid core

theorem Imports.unique {log : Log} {a b : List Digest} {out : Digest}
    (good : ¬ Bad log) (ha : Imports log a out) (hb : Imports log b out) : a = b := by
  have h := congrArg List.reverse
    (Chain.unique good (Absorb.chain ha Chain.start) (Absorb.chain hb Chain.start))
  simp only [List.reverse_cons, List.append_nil, List.reverse_append, List.reverse_reverse] at h
  exact (List.cons.inj h).2

end VLean.L
