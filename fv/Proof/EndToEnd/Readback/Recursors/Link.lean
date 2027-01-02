import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Assignment
import Proof.K.Slot.CtorPositions

/-! Address coordinates determine a recursor's parent and suffix.
Numbers 1 through 99 name the auxiliaries of the first former. Zero is
the ordinary recursor of the former at the same member index. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl J0 K K.Expressions

abbrev Number := Fin 100

def suffix (n : Number) : String :=
  if n.val = 0 then "rec" else "rec_" ++ toString n.val

private def number (s : String) : Nat := (s.toList.drop 4).foldl (fun x c => 10*x + (c.toNat - 48)) 0

set_option maxHeartbeats 1500000 in
theorem suffix_injective : Function.Injective suffix := by
  have recover : ∀ i : Number, number (suffix i) = i.val := by decide
  intro i j eq
  exact Fin.ext ((recover i).symm.trans ((congrArg number eq).trans (recover j)))

/-- An original recursor has ordinal less than the number of formers.
The auxiliary at position k+j has suffix number j+1. -/
def Positions (k i j : F) (n : Number) : Prop :=
  (j.val < k.val ∧ i = j ∧ n.val = 0) ∨
    (k.val ≤ j.val ∧ i = 0 ∧ n.val = j.val - k.val + 1)

def Width (log : Log) (bound : J0.Digest) (k : F) : Prop :=
  ∃ block interfaces u np rest,
    Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound ∧
    Absorb log J0.zero ([52, u, np, k, 0, 0, 0, 0] :: rest) block

def AtRole (log : Log) (bound address : J0.Digest) (role i : F) : Prop :=
  Absorb log J0.zero [address![54, role, i, 0], bound] address

def Link (log : Log) (parent child : J0.Digest) (n : Number) : Prop :=
  ∃ bound k i j, Width log bound k ∧ Positions k i j n ∧
    AtRole log bound parent 0 i ∧ AtRole log bound child 2 j

variable {log : Log} {parent parent' child child' bound bound' address : J0.Digest}
  {n n' : Number} {i i' k k' role role' : F}

theorem Width.unique (good : ¬Bad log) (a : Width log bound k) (b : Width log bound k') :
    k = k' := by
  obtain ⟨_, _, _, _, _, left, width⟩ := a
  obtain ⟨_, _, _, _, _, right, width'⟩ := b
  have eq := (blocks_of_absorb good left).symm.trans (blocks_of_absorb good right)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, _⟩ := eq
  have sizes := (blocks_of_absorb good width).symm.trans (blocks_of_absorb good width')
  simp only [List.cons.injEq, and_true, true_and] at sizes
  exact sizes.1.2.2

theorem AtRole.unique (good : ¬Bad log) (a : AtRole log bound address role i)
    (b : AtRole log bound' address role' i') :
    role = role' ∧ i = i' ∧ bound = bound' := by
  have eq := (blocks_of_absorb good a).symm.trans (blocks_of_absorb good b)
  simpa only [List.cons.injEq, and_true, true_and, and_assoc] using eq

theorem Link.disjoint (good : ¬Bad log) (a : Link log parent child n)
    (b : Link log child child' n') : False := by
  obtain ⟨_, _, _, _, _, _, _, c⟩ := a
  obtain ⟨_, _, _, _, _, _, f, _⟩ := b
  exact (by decide : (2 : F) ≠ 0) (c.unique good f).1

theorem Link.parent_unique (good : ¬Bad log) (functional : Functional log)
    (a : Link log parent child n) (b : Link log parent' child n') :
    parent = parent' ∧ n = n' := by
  obtain ⟨_, _, i, _, width, pos, p, c⟩ := a
  obtain ⟨_, _, i', _, width', pos', p', c'⟩ := b
  obtain ⟨_, rfl, rfl⟩ := c.unique good c'
  cases width.unique good width'
  unfold Positions at pos pos'
  have eq : i = i' := by rcases pos with h|h <;> rcases pos' with g|g <;> grind
  subst i'
  exact ⟨Slot.CtorPositions.absorb_functional functional p p', Fin.ext (by omega)⟩

theorem Link.child_unique (good : ¬Bad log) (functional : Functional log)
    (a : Link log parent child n) (b : Link log parent child' n) : child = child' := by
  obtain ⟨_, _, _, j, width, pos, p, c⟩ := a
  obtain ⟨_, _, _, j', width', pos', p', c'⟩ := b
  obtain ⟨_, rfl, rfl⟩ := p.unique good p'
  cases width.unique good width'
  unfold Positions at pos pos'
  have eq : j = j' := by
    rcases pos with ⟨_, a, _⟩|h <;> rcases pos' with ⟨_, b, _⟩|g
    · exact a.symm.trans b
    all_goals apply Fin.ext; omega
  subst j'
  exact Slot.CtorPositions.absorb_functional functional c c'

end VLean.EndToEnd.Recursors
