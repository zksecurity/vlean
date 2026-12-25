import Proof.EndToEnd.Readback.Pins.Paths

/-! Random access to the preimages of the setup graph.

The generated steps form an array of about nine thousand pairs, too long to
search once for every node of a term. Here they are packed into one natural
number, which the kernel can index by shifting. `preimage` follows the steps
back from a node and returns the node numbers of its preimage. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)

/-- Fourteen bits for each operand, the first step in the lowest bits. -/
def pack : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => (e.1 + 2 ^ 14 * e.2) + 2 ^ 28 * pack es

def unpackStep (n i : Nat) : Nat × Nat :=
  let word := (n / 2 ^ (28 * i)) % 2 ^ 28
  (word % 2 ^ 14, word / 2 ^ 14)

private theorem unpackStep_pack {es : List (Nat × Nat)}
    (small : ∀ e ∈ es, e.1 < 2 ^ 14 ∧ e.2 < 2 ^ 14) {i : Nat} (lt : i < es.length) :
    unpackStep (pack es) i = es[i] := by
  induction es generalizing i with
  | nil => simp at lt
  | cons e es ih =>
    obtain ⟨left, right⟩ := small e List.mem_cons_self
    cases i with
    | zero =>
      simp only [unpackStep, pack, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      apply Prod.ext <;> dsimp only <;> omega
    | succ i =>
      have shift : pack (e :: es) / 2 ^ (28 * (i + 1)) = pack es / 2 ^ (28 * i) := by
        rw [show 28 * (i + 1) = 28 + 28 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        congr 1
        rw [pack]
        omega
      rw [unpackStep, shift]
      exact ih (fun e h => small e (List.mem_cons_of_mem _ h)) (Nat.lt_of_succ_lt_succ lt)

open Lean Elab Term in
/-- The packed steps as a literal. `packed_eq` compares it with the generated array. -/
def packed : Nat := by_elab return mkRawNatLit (pack SetupData.steps.toList)

open Lean Elab Term in
def stepCount : Nat := by_elab return mkRawNatLit SetupData.steps.size

set_option maxRecDepth 100000 in
private theorem packed_eq : (Nat.beq (pack SetupData.steps.toList) packed &&
    Nat.beq SetupData.steps.toList.length stepCount &&
    SetupData.steps.toList.all fun e => Nat.blt e.1 (2 ^ 14) && Nat.blt e.2 (2 ^ 14)) = true := by
  rw [SetupData.steps, Array.toList_flatten]
  decide +kernel

theorem packed_step {i : Nat} (lt : i < stepCount) :
    SetupData.steps[i]? = some (unpackStep packed i) := by
  have checked := packed_eq
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at checked
  obtain ⟨⟨eq, size⟩, small⟩ := checked
  have lt' : i < SetupData.steps.toList.length := size ▸ lt
  rw [← eq, unpackStep_pack small lt', ← Array.getElem?_toList, List.getElem?_eq_getElem lt']

/-- Evaluate a number before passing it on. Without this step the kernel would
substitute the unevaluated number, and the terms it caches would keep growing. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

/-- The node numbers of the preimage of a node, in the order of absorption. -/
def preimage : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    if Nat.beq n 0 then some acc
    else if Nat.ble 459 n && Nat.blt (n - 459) stepCount then
      let e := unpackStep packed (n - 459)
      force e.1 fun left => force e.2 fun right => preimage fuel left (right :: acc)
    else none

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

set_option maxRecDepth 3000 in
private theorem preimage_absorb (replay : ExportCore.SetupReplay arena params log)
    {fuel n : Nat} {acc xs : List Nat} {d : J0.Digest} (found : preimage fuel n acc = some xs)
    (rest : Absorb log (arena n).toList (acc.map fun i => (arena i).toList) d) :
    Absorb log J0.zero (xs.map fun i => (arena i).toList) d := by
  induction fuel generalizing n acc with
  | zero => cases found
  | succ fuel ih =>
    rw [preimage] at found
    split at found
    · next zero =>
      obtain rfl := Nat.eq_of_beq_eq_true zero
      cases found
      rwa [replay.literal _ _ (by rfl : SetupData.literals[0]? = some #v[0,0,0,0,0,0,0,0])] at rest
    · split at found
      · next bound =>
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at bound
        dsimp only at found
        rw [force_eq, force_eq] at found
        have step := replay.step (n - 459) _ _ (packed_step bound.2)
        rw [show SetupData.literals.size = 459 by rfl, Nat.add_sub_of_le bound.1] at step
        exact ih found (.step step rest)
      · cases found

/-- A computed preimage is a chain of compressions in the shared log. -/
theorem preimage_logged (replay : ExportCore.SetupReplay arena params log)
    {fuel n : Nat} {xs : List Nat} (found : preimage fuel n [] = some xs) :
    Absorb log J0.zero (xs.map fun i => (arena i).toList) (arena n).toList :=
  preimage_absorb replay found .done

/-- Without a collision it is the one that the shared log opens. -/
theorem preimage_blocks (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    {fuel n : Nat} {xs : List Nat} (found : preimage fuel n [] = some xs) :
    blocks log (arena n).toList = xs.map fun i => (arena i).toList :=
  blocks_of_absorb good (preimage_logged replay found)

end VLean.EndToEnd.ReservedPoints
