import Proof.EndToEnd.Readback.Unique

/-! The digest of a name as `nameHash` computes it.

`ReadsName` cannot replace this relation. It ignores the padding of the last
block, and it reads each node with an unknown tag as the anonymous name. So
many digests can read as one name. `Spelled` keeps every block that the hash
absorbs, and a functional log has one digest for each name. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open J0.Encoding (unpack)
open private limbs packed chunks digits codePoints from Proof.EndToEnd.Encoder.Term
open private resolve_blocks from Proof.EndToEnd.Readback.Literals
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

/-- The blocks after the header and the parent. -/
def trailingBlocks : Nat → List Nat → List J0.Digest
  | 0, _ | _, [] => []
  | fuel + 1, xs => unpack (limbs (xs.take 8)) :: trailingBlocks fuel (xs.drop 8)

/-- All blocks that a name node absorbs. -/
def nameBlocks (tag : Nat) (xs : List Nat) (parent : J0.Digest) : List J0.Digest :=
  unpack (limbs (tag :: xs.length :: xs.take 6)) :: parent ::
    trailingBlocks (((xs.drop 6).length + 7) / 8) (xs.drop 6)

def textBlocks (s : String) (parent : J0.Digest) : List J0.Digest :=
  nameBlocks 33 (codePoints s) parent

def numeralBlocks (n : Nat) (parent : J0.Digest) : List J0.Digest :=
  nameBlocks 34 (digits n) parent

/-- The digest is the hash of the name, and each call is in the log. -/
inductive Spelled (log : J0.Log) : ConLeche.Name → J0.Digest → Prop
  | anonymous {d : J0.Digest} (root : J0.Absorb log J0.zero [J0.header 32] d) :
      Spelled log .anonymous d
  | str {p : ConLeche.Name} {s : String} {x d : J0.Digest} (parent : Spelled log p x)
      (node : J0.Absorb log J0.zero (textBlocks s x) d) : Spelled log (.str p s) d
  | num {p : ConLeche.Name} {n : Nat} {x d : J0.Digest} (parent : Spelled log p x)
      (node : J0.Absorb log J0.zero (numeralBlocks n x) d) : Spelled log (.num p n) d

variable {log : J0.Log} {ds : Array Digest} {s f : Schedule} {i : Ref} {name : ConLeche.Name}

theorem absorb_functional (functional : J0.Functional log) {start x y : J0.Digest}
    {blocks : List J0.Digest} (first : J0.Absorb log start blocks x)
    (second : J0.Absorb log start blocks y) : x = y := by
  induction first with
  | done => cases second; rfl
  | step call _ ih =>
    cases second with
    | step other tail =>
      obtain rfl := functional _ call _ other rfl rfl
      exact ih tail

/-- A name has one digest in a functional log. -/
theorem Spelled.unique (functional : J0.Functional log) {x y : J0.Digest}
    (left : Spelled log name x) (right : Spelled log name y) : x = y := by
  induction left generalizing y with
  | anonymous root => cases right with | anonymous root' => exact absorb_functional functional root root'
  | str _ node ih =>
    cases right with
    | str parent node' =>
      obtain rfl := ih parent
      exact absorb_functional functional node node'
  | num _ node ih =>
    cases right with
    | num parent node' =>
      obtain rfl := ih parent
      exact absorb_functional functional node node'

private theorem resolve_chunks {xs : List Nat} {blocks : List Digest} {fuel : Nat}
    (run : (chunks fuel xs).mapM (Payload.resolve ds) = some blocks) :
    blocks.map unpack = trailingBlocks fuel xs := by
  induction fuel generalizing xs blocks with
  | zero =>
    obtain rfl := Option.some.inj run
    rfl
  | succ fuel ih =>
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj run
      rfl
    | cons x xs =>
      rw [chunks, List.mapM_cons] at run
      · obtain ⟨d, first, rest⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨tail, more, last⟩ := Option.bind_eq_some_iff.mp rest
        obtain rfl := Option.some.inj first
        obtain rfl := Option.some.inj last
        rw [List.map_cons, ih more]
        rfl
      · simp

private theorem packed_blocks {tag : Nat} {xs : List Nat} {parent : Ref}
    (built : (packed tag xs [parent]).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧
      J0.Absorb log J0.zero (nameBlocks tag xs (digestAt ds parent)) (digestAt ds i) := by
  unfold packed at built
  obtain ⟨before, all, out, data, output, hash⟩ := Logged.emit built h
  obtain ⟨blocks, payload, split⟩ := resolve_blocks data
  rw [split, resolve_chunks payload] at hash
  have value : digestAt ds i = unpack out := by rw [digestAt, output, Option.getD_some]
  exact ⟨before, value ▸ hash⟩

/-- A run of `nameHash` spells its input. -/
theorem spelled_of_run (built : (nameHash name).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ Spelled log name (digestAt ds i) := by
  induction name generalizing s i f with
  | anonymous =>
    obtain ⟨before, opened⟩ := logged_hash built h
    exact ⟨before, .anonymous opened⟩
  | str p str ih =>
    rw [nameHash] at built
    obtain ⟨_, _, parentRun, suffix⟩ := build_bind_iff.mp built
    obtain ⟨mid, node⟩ := packed_blocks suffix h
    obtain ⟨before, parent⟩ := ih parentRun mid
    exact ⟨before, .str parent node⟩
  | num p num ih =>
    rw [nameHash] at built
    obtain ⟨_, _, parentRun, suffix⟩ := build_bind_iff.mp built
    obtain ⟨mid, node⟩ := packed_blocks suffix h
    obtain ⟨before, parent⟩ := ih parentRun mid
    exact ⟨before, .num parent node⟩

end VLean.EndToEnd.Encoder
