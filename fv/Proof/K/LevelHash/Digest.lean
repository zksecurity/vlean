import Proof.K.Expressions.Digest

/-! Log-only readers for levels and length-tagged lists of levels.
A level opening justifies a finite depth cutoff even when the log contains
unrelated calls with no finite structural interpretation. -/

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0

def scalarHeader (tag value : F) : Digest := tag :: value :: List.replicate 6 0

def interpret (next : Digest → Level) (blocks : List Digest) : Level :=
  let head := blocks.headD []
  match (head.headD 0).val with
  | 2 => .succ (next (blocks[1]?.getD []))
  | 3 => .max (next (blocks[1]?.getD [])) (next (blocks[2]?.getD []))
  | 4 => .imax (next (blocks[1]?.getD [])) (next (blocks[2]?.getD []))
  | 5 => .param (head[1]?.getD 0).val
  | _ => .zero

noncomputable def readDepth (log : Log) : Nat → Digest → Level
  | 0, _ => .zero
  | n + 1, d => interpret (readDepth log n) (Expressions.blocks log d)

def Reads (log : Log) (d : Digest) (u : Level) : Prop :=
  ∃ depth, ∀ n ≥ depth, readDepth log n d = u

noncomputable def readLevel (log : Log) (d : Digest) : Level := by
  classical
  exact if h : ∃ u, Reads log d u then h.choose else .zero

theorem Reads.eq {log : Log} {d : Digest} {u : Level} (h : Reads log d u) :
    readLevel log d = u := by
  have found : ∃ v, Reads log d v := ⟨_, h⟩
  rw [readLevel, dite_eq_left found]
  obtain ⟨m, hm⟩ := found.choose_spec
  obtain ⟨n, hn⟩ := h
  exact (hm (max m n) (le_max_left _ _)).symm.trans (hn _ (le_max_right _ _))

private theorem Reads.step {log : Log} {d : Digest} {u : Level} {bs : List Digest}
    (good : ¬Bad log) (h : Absorb log zero bs d)
    (eventually : ∃ m, ∀ n ≥ m, interpret (readDepth log n) bs = u) :
    Reads log d u := by
  obtain ⟨m, hm⟩ := eventually
  refine ⟨m + 1, ?_⟩
  rintro (_ | n) le
  · omega
  rw [readDepth, Expressions.blocks_of_absorb good h]
  exact hm n (Nat.le_of_succ_le_succ le)

variable {log : Log} {d x y : Digest} {u v : Level}

theorem Reads.zero (good : ¬Bad log) (h : Hash log 1 [] d) : Reads log d .zero :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.param (good : ¬Bad log) {i : F} (h : Absorb log J0.zero [scalarHeader 5 i] d) :
    Reads log d (.param i.val) :=
  Reads.step good h ⟨0, fun _ _ => rfl⟩

theorem Reads.succ (good : ¬Bad log) (h : Hash log 2 [x] d) (child : Reads log x u) :
    Reads log d (.succ u) := by
  obtain ⟨m, hm⟩ := child
  exact Reads.step good h ⟨m, fun n le => congrArg Level.succ (hm n le)⟩

theorem Reads.max (good : ¬Bad log) (h : Hash log 3 [x, y] d)
    (left : Reads log x u) (right : Reads log y v) : Reads log d (.max u v) := by
  obtain ⟨m, hm⟩ := left
  obtain ⟨n, hn⟩ := right
  exact Reads.step good h ⟨Nat.max m n, fun k le => congrArg₂ Level.max
    (hm k (Nat.le_trans (le_max_left _ _) le)) (hn k (Nat.le_trans (le_max_right _ _) le))⟩

theorem Reads.imax (good : ¬Bad log) (h : Hash log 4 [x, y] d)
    (left : Reads log x u) (right : Reads log y v) : Reads log d (.imax u v) := by
  obtain ⟨m, hm⟩ := left
  obtain ⟨n, hn⟩ := right
  exact Reads.step good h ⟨Nat.max m n, fun k le => congrArg₂ Level.imax
    (hm k (Nat.le_trans (le_max_left _ _) le)) (hn k (Nat.le_trans (le_max_right _ _) le))⟩

/-- The order of payload blocks is the order of the array elements. -/
noncomputable def readLevels (log : Log) (d : Digest) : List Level :=
  ((Expressions.blocks log d).drop 1).map (readLevel log)

/-- The header carries the terminal length, including on intermediate prefixes. -/
def ListOpening (log : Log) (total : F) (d : Digest) (us : List Level) : Prop :=
  ∃ payload, Absorb log zero (scalarHeader 6 total :: payload) d ∧ payload.map (readLevel log) = us

theorem ListOpening.eq {total : F} {us : List Level} (good : ¬Bad log)
    (h : ListOpening log total d us) : readLevels log d = us := by
  obtain ⟨payload, hash, eq⟩ := h
  simpa only [readLevels, Expressions.blocks_of_absorb good hash, List.drop_succ_cons, List.drop_zero] using eq

private theorem absorb_snoc {start stop out : Digest} {bs : List Digest}
    (h : Absorb log start bs stop) (call : (⟨stop, x, out⟩ : Call) ∈ log) :
    Absorb log start (bs ++ [x]) out := by
  induction h with
  | done => exact .step call .done
  | step h _ ih => exact .step h (ih call)

theorem ListOpening.nil {total : F}
    (call : (⟨zero, scalarHeader 6 total, d⟩ : Call) ∈ log) :
    ListOpening log total d [] :=
  ⟨[], .step call .done, rfl⟩

theorem ListOpening.snoc {total : F} {us : List Level}
    (h : ListOpening log total x us) (child : Reads log y u)
    (call : (⟨x, y, d⟩ : Call) ∈ log) : ListOpening log total d (us ++ [u]) := by
  obtain ⟨payload, hash, eq⟩ := h
  exact ⟨payload ++ [y], absorb_snoc hash call, by simp only [List.map_append, List.map_cons,
    List.map_nil, eq, child.eq]⟩

end VLean.K.LevelHash
