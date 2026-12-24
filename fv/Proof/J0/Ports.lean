/-
Interfaces between the bus proof, individual row proofs and the inductions
on ranks and tree sizes. All of these predicates are on the proof side.
-/
import Proof.J0.Reference.Boundary

set_option autoImplicit false
namespace VLean.J0
open Swirl

def Sent (es : List Event) (bus : Nat) (msg : List F) : Prop := ((bus, msg), 1) ∈ es
def Received (es : List Event) (bus : Nat) (msg : List F) : Prop := ((bus, msg), -1) ∈ es

def Signed (es : List Event) (sends receives : List Nat) : Prop :=
  ∀ e ∈ es, e.2 = 0 ∨ (e.2 = 1 ∧ e.1.1 ∈ sends) ∨ (e.2 = -1 ∧ e.1.1 ∈ receives)

def ByteOK (es : List Event) : Prop :=
  ∀ x : F, Sent es 17 [x, 8] → x.val < 256

def raw (left out : Digest) : Digest := List.zipWith (· - ·) out left

def HashOK (log : Log) (es : List Event) : Prop :=
  ∀ x y z : Digest, x.length = 8 → y.length = 8 → z.length = 8 →
    Sent es 2 (x ++ y ++ raw x z) → (⟨x, y, z⟩ : Call) ∈ log


/-- Each request on this bus can be followed to a live receiver. -/
def Source (a : Air) (width bus : Nat) (s : Setup) (es : List Event) : Prop :=
  ∀ msg, Sent es bus msg → ∃ (r : Frame) (out : List Event),
    r.cur.size = width ∧ row a s.params r = some out ∧
    Received out bus msg ∧ (∀ e ∈ out, e ∈ es)

def PathOK (log : Log) (es : List Event) : Prop :=
  ∀ (i k : F) (x t : Digest), x.length = 8 → t.length = 8 →
    Sent es 82 ([i,k] ++ x ++ t) →
    ∃ p : Path, p.length = k.val ∧ k.val ≤ 256 ∧ Fold log x p t

def DoubleOK (log : Log) (es : List Event) : Prop :=
  ∀ (k : F) (a b t u : Digest), a.length = 8 → b.length = 8 → t.length = 8 → u.length = 8 →
    Sent es 84 ([k] ++ a ++ b ++ t ++ u) →
    ∃ p : Path, p.length = k.val ∧ k.val ≤ 256 ∧ Fold log a p t ∧ Fold log b p u

def ItemOK (log : Log) (es : List Event) : Prop :=
  ∀ (i n : F) (x t : Digest), x.length = 8 → t.length = 8 →
    Sent es 85 ([i,n] ++ x ++ t) → Rearrange log t x

/-- A row has read every limb in this public value block. -/
def Reads (es : List Event) (slot air : F) (xs : List F) : Prop :=
  ∀ (i : Nat) (v : F), xs[i]? = some v → Received es 15 [slot, air, Swirl.ofNat i, v]

/-- Results of matching the key row's reads to one child's public values. -/
structure KeyReads (es : List Event) (slot : F) (c : Child) : Prop where
  key : ∀ xs : List F, xs.length = 66 → Reads es slot 0 xs → xs = c.keyValues
  pre : ∀ xs, Received es 36 (slot :: xs) → xs = c.preHash

structure RootReads (es : List Event) (a : Child) (b : Option Child) : Prop where
  first : ∀ xs : List F, xs.length = 16 → Reads es 0 1 xs → xs = a.roots.values
  second : ∀ xs : List F, xs.length = 16 → Reads es 1 1 xs → ∃ c, b = some c ∧ xs = c.roots.values

end VLean.J0
