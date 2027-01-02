import Proof.EndToEnd.Readback.Pins.Trace
import Proof.K.Literals.Compression

/-! A checked list of node numbers yields the actual preimage in the
shared log. Literal payloads are read from the generated table. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)


variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

private theorem path_logged (replay : ExportCore.SetupReplay arena params log)
    {node : Nat} {xs : List Nat} (ok : check (fun i => SetupData.steps.toList[i]?) node xs = true) :
    Absorb log J0.zero (xs.reverse.map fun i => (arena i).toList) (arena node).toList := by
  induction xs generalizing node with
  | nil =>
    simp [check] at ok
    subst node
    rw [replay.literal _ _ (by rfl : SetupData.literals[0]? = some #v[0,0,0,0,0,0,0,0])]
    exact .done
  | cons r tail ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
      beq_iff_eq] at ok
    obtain ⟨le, ⟨l, y⟩, read, rfl, prev⟩ := ok
    have step := replay.step (node - 460) l y (by simpa using read)
    rw [show SetupData.literals.size = 460 by rfl, Nat.add_sub_of_le le] at step
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact Literals.absorb_snoc (ih prev) step

def payload (arena : Nat → Vector F 8) (i : Nat) : J0.Digest :=
  ((SetupData.literals[i]?).getD (arena i)).toList

theorem read_path (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (n : Nat) (xs : List Nat) (mem : (n, xs) ∈ paths) :
    blocks log (arena n).toList = xs.map (payload arena) := by
  have ok : check (fun i => SetupData.steps.toList[i]?) n xs.reverse = true :=
    List.all_eq_true.mp checked (n, xs) mem
  have opening := path_logged replay ok
  rw [List.reverse_reverse] at opening
  rw [blocks_of_absorb good opening]
  apply List.map_congr_left
  intro i _
  unfold payload
  cases h : SetupData.literals[i]? with
  | none => rfl
  | some d => rw [replay.literal _ _ h]; rfl

end VLean.EndToEnd.Pins
