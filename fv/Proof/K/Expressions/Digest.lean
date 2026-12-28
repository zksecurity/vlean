import Proof.K.Judgment.Boundary
import Spec.Rules.Term

/-! Reading terms by digest across batches. A finite opening certifies
that the result stops depending on the depth cutoff. No order on all
digests in a permutation log is assumed. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl J0

/-- External stores in a fixed declaration context. The same address
must receive the same slot number on both sides of a transfer. -/
structure References where
  level : Digest → Level
  levels : Digest → List Level
  slot : Digest → Nat
  nat : Digest → Nat
  string : Digest → String

noncomputable def blocks (log : Log) (d : Digest) : List Digest := by
  classical
  exact if h : ∃ bs, Absorb log zero bs d then h.choose else []

theorem blocks_of_absorb {log : Log} {d : Digest} {bs : List Digest}
    (good : ¬Bad log) (h : Absorb log zero bs d) : blocks log d = bs := by
  have found : ∃ xs, Absorb log zero xs d := ⟨_, h⟩
  rw [blocks, dite_eq_left found]
  have eq := Chain.unique good (found.choose_spec.chain .start) (h.chain .start)
  simpa only [List.append_nil, List.reverse_reverse] using congrArg List.reverse eq

def interpret (refs : References) (next : Digest → VLean.Expr)
    (d : Digest) (bs : List Digest) : VLean.Expr :=
  let header := bs.headD []
  let scalar := (header[1]?.getD 0).val
  let x := bs[1]?.getD []
  let y := bs[2]?.getD []
  let z := bs[3]?.getD []
  match (header.headD 0).val with
  | 16 => .bvar scalar
  | 17 => .sort (refs.level x)
  | 18 => .const (refs.slot x) (refs.levels y)
  | 19 => .app (next x) (next y)
  | 20 => .lam (next x) (next y)
  | 21 => .pi (next x) (next y)
  | 22 => .letE (next x) (next y) (next z)
  | 23 => .proj (refs.slot x) scalar (next y)
  | 24 => .natLit (refs.nat d)
  | 25 => .strLit (refs.string d)
  | 27 => .fvar scalar (next x)
  | _ => .bvar 0

noncomputable def readDepth (log : Log) (refs : References) : Nat → Digest → VLean.Expr
  | 0, _ => .bvar 0
  | n+1, d => interpret refs (readDepth log refs n) d (blocks log d)

def Reads (log : Log) (refs : References) (d : Digest) (e : VLean.Expr) : Prop :=
  ∃ depth, ∀ n ≥ depth, readDepth log refs n d = e

noncomputable def readDigest (log : Log) (refs : References) (d : Digest) : VLean.Expr := by
  classical
  exact if h : ∃ e, Reads log refs d e then h.choose else .bvar 0

variable {log : Log} {refs : References} {d x y z : Digest} {s : F}
  {a b c : VLean.Expr}

theorem Reads.unique (l : Reads log refs d a) (r : Reads log refs d b) : a = b := by
  obtain ⟨m, hm⟩ := l
  obtain ⟨n, hn⟩ := r
  exact (hm (max m n) (le_max_left _ _)).symm.trans (hn _ (le_max_right _ _))

theorem Reads.eq (h : Reads log refs d a) : readDigest log refs d = a := by
  have found : ∃ e, Reads log refs d e := ⟨_, h⟩
  rw [readDigest, dite_eq_left found]
  exact found.choose_spec.unique h

theorem Reads.step {bs : List Digest} (good : ¬Bad log) (h : Absorb log zero bs d)
    (eventually : ∃ m, ∀ n ≥ m, interpret refs (readDepth log refs n) d bs = a) :
    Reads log refs d a := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m+1, ?_⟩
  rintro (_|n) le
  · omega
  rw [readDepth, blocks_of_absorb good h]
  exact hm n (Nat.le_of_succ_le_succ le)

theorem Reads.app (good : ¬Bad log) (h : Hash log 19 [x,y] d)
    (l : Reads log refs x a) (r : Reads log refs y b) :
    Reads log refs d (.app a b) := by
  obtain ⟨m, lm⟩ := l
  obtain ⟨n, rn⟩ := r
  apply Reads.step good h
  refine ⟨max m n, fun k le => ?_⟩
  exact congrArg₂ VLean.Expr.app (lm k (le_max_left _ _ |>.trans le))
    (rn k (le_max_right _ _ |>.trans le))

theorem Reads.lam (good : ¬Bad log) (h : Hash log 20 [x,y] d)
    (l : Reads log refs x a) (r : Reads log refs y b) :
    Reads log refs d (.lam a b) := by
  obtain ⟨m, lm⟩ := l
  obtain ⟨n, rn⟩ := r
  apply Reads.step good h
  refine ⟨max m n, fun k le => ?_⟩
  exact congrArg₂ VLean.Expr.lam (lm k (le_max_left _ _ |>.trans le))
    (rn k (le_max_right _ _ |>.trans le))

theorem Reads.pi (good : ¬Bad log) (h : Hash log 21 [x,y] d)
    (l : Reads log refs x a) (r : Reads log refs y b) :
    Reads log refs d (.pi a b) := by
  obtain ⟨m, lm⟩ := l
  obtain ⟨n, rn⟩ := r
  apply Reads.step good h
  refine ⟨max m n, fun k le => ?_⟩
  exact congrArg₂ VLean.Expr.pi (lm k (le_max_left _ _ |>.trans le))
    (rn k (le_max_right _ _ |>.trans le))


theorem Reads.letE (good : ¬Bad log) (h : Hash log 22 [x,y,z] d)
    (l : Reads log refs x a) (r : Reads log refs y b) (t : Reads log refs z c) :
    Reads log refs d (.letE a b c) := by
  obtain ⟨i, li⟩ := l
  obtain ⟨j, rj⟩ := r
  obtain ⟨k, tk⟩ := t
  apply Reads.step good h
  refine ⟨max i (max j k), fun n le => ?_⟩
  change VLean.Expr.letE (readDepth log refs n x) (readDepth log refs n y)
    (readDepth log refs n z) = _
  rw [li n (by omega), rj n (by omega), tk n (by omega)]

theorem Reads.fvar (good : ¬Bad log)
    (h : Absorb log zero [27 :: s :: List.replicate 6 0, x] d)
    (child : Reads log refs x a) : Reads log refs d (.fvar s.val a) := by
  obtain ⟨m, hm⟩ := child
  exact Reads.step good h ⟨m, fun n le => congrArg (VLean.Expr.fvar s.val) (hm n le)⟩

theorem Reads.proj (good : ¬Bad log)
    (h : Absorb log zero [23 :: s :: List.replicate 6 0, x, y] d)
    (child : Reads log refs y a) : Reads log refs d (.proj (refs.slot x) s.val a) := by
  obtain ⟨m, hm⟩ := child
  exact Reads.step good h ⟨m, fun n le => congrArg (VLean.Expr.proj (refs.slot x) s.val) (hm n le)⟩

theorem Reads.const (good : ¬Bad log) (h : Hash log 18 [x,y] d) :
    Reads log refs d (.const (refs.slot x) (refs.levels y)) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.bvar (good : ¬Bad log)
    (h : Absorb log zero [16 :: s :: List.replicate 6 0] d) :
    Reads log refs d (.bvar s.val) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.sort (good : ¬Bad log) (h : Hash log 17 [x] d) :
    Reads log refs d (.sort (refs.level x)) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.natLit {tail : Digest} {rest : List Digest} (good : ¬Bad log)
    (h : Absorb log zero ((24 :: tail) :: rest) d) : Reads log refs d (.natLit (refs.nat d)) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.strLit {tail : Digest} {rest : List Digest} (good : ¬Bad log)
    (h : Absorb log zero ((25 :: tail) :: rest) d) : Reads log refs d (.strLit (refs.string d)) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

end VLean.K.Expressions
