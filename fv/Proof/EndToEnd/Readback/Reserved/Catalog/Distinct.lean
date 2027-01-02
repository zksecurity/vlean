import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Names
import Proof.EndToEnd.Readback.Recursors.Assignment

/-! Give the declarations referred to by the reserved records their setup names.
The missing constructor of Lean.Syntax is named only if its address is present. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Core.Admission Encoder Recursors
open K.History (Assignment Setup)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open K.Expressions (blocks blocks_of_absorb)
open ConLeche (Name)
open private stem suffix_prefix from Proof.EndToEnd.Readback.Recursors.Assignment

abbrev missingName := Reserved.leanSyntaxName.str "missing"

def Missing (arena : Nat → Vector F 8) (log : Log) (d : J0.Digest) : Prop :=
  Absorb log J0.zero [address![54,1,0,0],(arena 9639).toList] d

def names := dependencies ++ Catalog.extra

def children := (9639, 0, missingName) :: Catalog.children

def Wants (arena : Nat → Vector F 8) (log : Log) (d : J0.Digest) (a : Name) : Prop :=
  (∃ i : Nat, (i,a) ∈ names ∧ d = (arena i).toList) ∨
    ∃ root j, (root,j,a) ∈ children ∧ Catalog.Child arena log root j d

def Readable (arena : Nat → Vector F 8) (log : Log) : Prop :=
  ∀ d a, Wants arena log d a → addressName log d = a ∧
    ((blocks log d).headD []).take 6 ≠ address![54, 2]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem covers : ∀ i : Pins.Index, (addressNode i, Pins.label i) ∈ dependencies := by
  decide

theorem simple : names.all (fun e => stem e.2 &&
    !(children.map (fun x => x.2.2)).contains e.2) := by decide

theorem simple_children : children.all (fun e => stem e.2.2) := by decide

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8000 in
private theorem different : names.Pairwise (fun a b => a.2 ≠ b.2) := by decide

private theorem children_different :
    (children.map (fun x => ((x.1, x.2.1), x.2.2))).Pairwise (fun a b => a.2 ≠ b.2) := by
  decide

private theorem apart {i r j : Nat} {a : Name} (f : (i,a) ∈ names) (c : (r,j,a) ∈ children) :
    False := by
  have ne := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple _ f)).2
  have mem : a ∈ children.map (fun x => x.2.2) := List.mem_map.mpr ⟨_, c, rfl⟩
  simp [mem] at ne

private theorem determines {α : Type} {xs : List (α × Name)} {i j : α} {a : Name}
    (pairs : xs.Pairwise (fun v w => v.2 ≠ w.2))
    (left : (i,a) ∈ xs) (right : (j,a) ∈ xs) : i = j := by
  induction xs with
  | nil => cases left
  | cons h t ih =>
    obtain ⟨avoid, pairs⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp left with e|l <;> rcases List.mem_cons.mp right with f|r
    · exact congrArg Prod.fst (e.trans f.symm)
    · subst h
      exact (avoid _ r rfl).elim
    · subst h
      exact (avoid _ l rfl).elim
    · exact ih pairs l r

variable {arena : Nat → Vector F 8} {params : Array F} {log : Log}
  {d d' : J0.Digest} {a : Name}

theorem Wants.stem_of (w : Wants arena log d a) : stem a := by
  rcases w with ⟨i, mem, _⟩ | ⟨_, _, mem, _⟩
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp simple _ mem)).1
  · exact List.all_eq_true.mp simple_children _ mem

theorem Wants.unique (functional : Functional log) (w : Wants arena log d a)
    (w' : Wants arena log d' a) : d = d' := by
  rcases w with ⟨i, hi, rfl⟩|⟨root, k, hk, h⟩ <;>
    rcases w' with ⟨j, hj, rfl⟩|⟨root', l, hl, g⟩
  · rw [determines different hi hj]
  · exact (apart hi hl).elim
  · exact (apart hj hk).elim
  · have eq : (root, k) = (root', l) := determines children_different
      (List.mem_map.mpr ⟨_, hk, rfl⟩) (List.mem_map.mpr ⟨_, hl, rfl⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact Slot.CtorPositions.absorb_functional functional h g

end VLean.EndToEnd.ReservedNames
