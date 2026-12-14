import Proof.J0.Encoding
import Proof.J0.Solution

/-! J0 soundness in the digest types of EndToEnd, for any permutation and
finite input set. Relating that set to the game handler is a separate step. -/

set_option autoImplicit false
namespace VLean.J0.Encoding
open Swirl

/-- One compression call per exposed permutation input. -/
noncomputable def logOf (p : Equiv.Perm EndToEnd.Block) (seen : Finset EndToEnd.Block) : Log :=
  seen.toList.map (call p)

/-- The compressed result of an input as a game digest. -/
def compressed (p : Equiv.Perm EndToEnd.Block) (x : EndToEnd.Block) : EndToEnd.Digest :=
  pack (call p x).out (call_sizes p x).2.2

/-- The zero game digest; `EndToEnd.Digest` has no `OfNat` instance. -/
def zeroDigest : EndToEnd.Digest := ⟨0, by unfold EndToEnd.N; positivity⟩

theorem mem_logOf (p : Equiv.Perm EndToEnd.Block) (seen : Finset EndToEnd.Block) (c : Call) :
    c ∈ logOf p seen ↔ ∃ x ∈ seen, call p x = c := by
  simp [logOf]

private theorem pack_eq_zero (d : Digest) (h : d.length = 8) :
    pack d h = zeroDigest ↔ d = zero := by
  have hz : pack zero (by simp [zero]) = zeroDigest := by
    apply Fin.ext
    simp [pack, zero, zeroDigest, Nat.ofDigits_cons]
  constructor
  · intro e
    rw [← unpack_pack d h, e, ← hz, unpack_pack]
  · rintro rfl
    exact hz

private theorem pack_inj (a b : Digest) (ha : a.length = 8) (hb : b.length = 8) :
    pack a ha = pack b hb ↔ a = b := by
  constructor
  · intro e
    rw [← unpack_pack a ha, e, unpack_pack]
  · rintro rfl
    rfl

private theorem unpack_inj (a b : EndToEnd.Digest) : unpack a = unpack b ↔ a = b := by
  constructor
  · intro e
    rw [← pack_unpack a, ← pack_unpack b]
    congr 1
  · rintro rfl
    rfl

theorem bad_logOf_iff (p : Equiv.Perm EndToEnd.Block) (seen : Finset EndToEnd.Block) :
    Bad (logOf p seen) ↔
      (∃ x ∈ seen, compressed p x = zeroDigest) ∨
      ∃ x ∈ seen, ∃ y ∈ seen, x ≠ y ∧ compressed p x = compressed p y := by
  have key : ∀ x y : EndToEnd.Block,
      ((call p x).out = (call p y).out ∧
        ((call p x).left ≠ (call p y).left ∨ (call p x).right ≠ (call p y).right)) ↔
      (x ≠ y ∧ compressed p x = compressed p y) := by
    intro x y
    have hout : (call p x).out = (call p y).out ↔ compressed p x = compressed p y :=
      (pack_inj _ _ _ _).symm
    have hne : ((call p x).left ≠ (call p y).left ∨ (call p x).right ≠ (call p y).right) ↔
        x ≠ y := by
      simp only [call, ne_eq, unpack_inj, ← not_and_or]
      exact not_congr Prod.ext_iff.symm
    rw [hout, hne, and_comm]
  simp only [Bad, mem_logOf]
  constructor
  · rintro (⟨c, ⟨x, hx, rfl⟩, hc⟩ | ⟨c, ⟨x, hx, rfl⟩, d, ⟨y, hy, rfl⟩, hcd⟩)
    · exact .inl ⟨x, hx, (pack_eq_zero _ _).2 hc⟩
    · exact .inr ⟨x, hx, y, hy, (key x y).1 hcd⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact .inl ⟨_, ⟨x, hx, rfl⟩, (pack_eq_zero _ _).1 h⟩
    · exact .inr ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (key x y).2 h⟩

/-- J0 soundness for the specified input set and a parent claim given as game digests. -/
theorem soundness_game (s : Setup) (p : Equiv.Perm EndToEnd.Block)
    (seen : Finset EndToEnd.Block) (pins : Pins) (a : Child) (b : Option Child)
    (parent : EndToEnd.Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (valid : Digest → Prop) (setup : s.Logged (logOf p seen))
    (sat : Accepted s (logOf p seen) pins a b (unpackRoots parent) heights witness stock)
    (children : ∀ c ∈ a :: b.toList, Authenticated pins c →
      Holds (logOf p seen) valid c.roots) :
    ((∃ x ∈ seen, compressed p x = zeroDigest) ∨
      ∃ x ∈ seen, ∃ y ∈ seen, x ≠ y ∧ compressed p x = compressed p y) ∨
    (Holds (logOf p seen) valid (unpackRoots parent) ∧
      (unpack parent.before = s.empty → Good (logOf p seen) valid (unpack parent.after))) := by
  have h := soundness s (logOf p seen) pins a b (unpackRoots parent) heights witness stock valid
    setup sat children
  rwa [bad_logOf_iff] at h

end VLean.J0.Encoding
