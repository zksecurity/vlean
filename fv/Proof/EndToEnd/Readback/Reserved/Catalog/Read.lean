import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Address
import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check

/-! Every catalog node reads as its listed name, every listed constructor
address does as well, and every listed recursor belongs to a listed former. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Encoder Read
open private flat from Proof.EndToEnd.Readback.Pins.Trace

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

set_option maxRecDepth 10000 in
/-- Slices of the catalog are separate reductions, which bounds the memory
of the kernel's caches. -/
private theorem slices_checked : ∀ k < 23,
    ((extra.drop (8 * k)).take 8).all (fun e => addressOk generated e.2 e.1) = true := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  intro k hk
  interval_cases k <;> decide +kernel

private theorem extra_checked {e : Nat × ConLeche.Name} (mem : e ∈ extra) :
    addressOk generated e.2 e.1 = true := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  have size : extra.length = 181 := rfl
  refine List.all_eq_true.mp (slices_checked (i / 8) (by omega)) _
    (List.mem_of_getElem? (i := i % 8) ?_)
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod,
    List.getElem?_eq_getElem lt]

set_option maxRecDepth 10000 in
private theorem children_checked :
    children.all (fun e => memberOk generated [1,0,ofNat e.2.1,0,0,0,0] e.2.2 e.1) = true := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

/-- Each catalog address reads as its listed name, and none of them opens to
a recursor. -/
theorem read (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∀ n name, (n, name) ∈ extra →
      addressName log (arena n).toList = name ∧
      ((K.Expressions.blocks log (arena n).toList).headD []).take 6 ≠ address![54, 2] :=
  fun _ _ mem => addressOk_reads replay good (extra_checked mem)

/-- A constructor without an address node reads as its listed name at every
opening of its member address. -/
theorem read_child (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∀ root j name, (root, j, name) ∈ children → ∀ d, Child arena log root j d →
      addressName log d = name ∧
      ((K.Expressions.blocks log d).headD []).take 6 ≠ address![54, 2] :=
  fun root j name mem _ opened =>
    memberOk_reads replay good (K.Expressions.blocks_of_absorb good opened) (by decide)
      (List.all_eq_true.mp children_checked (root, j, name) mem)

/-- The former of each listed recursor, in the same order. -/
private def parents : List Nat := [614, 838, 2592, 4387, 4514, 1169, 7458]

set_option maxRecDepth 10000 in
private theorem links_checked :
    (recursors.zip parents).all (fun e => linkOk generated e.2 e.1.1) = true := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem parents_listed : ∀ e ∈ recursors, ∃ m, (e, m) ∈ recursors.zip parents ∧
    ∃ parent, ((m, parent) ∈ dependencies ∨ (m, parent) ∈ extra) ∧ e.2 = .str parent "rec" := by
  simp only [recursors, parents, List.forall_mem_cons, List.zip_cons_cons]
  refine ⟨⟨614, by simp, _, .inl ?_, rfl⟩, ⟨838, by simp, _, .inl ?_, rfl⟩,
    ⟨2592, by simp, _, .inl ?_, rfl⟩, ⟨4387, by simp, _, .inl ?_, rfl⟩,
    ⟨4514, by simp, _, .inr ?_, rfl⟩, ⟨1169, by simp, _, .inr ?_, rfl⟩,
    ⟨7458, by simp, _, .inr ?_, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩ <;> decide

/-- Each listed recursor is the first recursor of a listed former and carries
its name with the ordinary suffix. -/
theorem links (replay : K.ExportCore.SetupReplay arena params log) (_good : ¬J0.Bad log) :
    ∀ n name, (n, name) ∈ recursors → ∃ m parent,
      ((m, parent) ∈ dependencies ∨ (m, parent) ∈ extra) ∧ name = .str parent "rec" ∧
      Recursors.Link log (arena m).toList (arena n).toList 0 := by
  intro n name mem
  obtain ⟨m, pair, parent, listed, named⟩ := parents_listed _ mem
  exact ⟨m, parent, listed, named,
    linkOk_link replay (List.all_eq_true.mp links_checked ((n, name), m) pair)⟩

set_option maxRecDepth 10000 in
private theorem headers_checked : ∀ e ∈ children, ∃ header node,
    word header = some address![54,1,0,ofNat e.2.1] ∧
    inputs generated node = some [header, 613] := by
  have zero : inputs generated 616 = some [59, 613] := by
    unfold generated
    rw [SetupData.steps, Array.toList_flatten, flat]
    decide +kernel
  have one : inputs generated 618 = some [60, 613] := by
    unfold generated
    rw [SetupData.steps, Array.toList_flatten, flat]
    decide +kernel
  have ordinals : ∀ e ∈ children, e.2.1 = 0 ∨ e.2.1 = 1 := by decide
  intro e mem
  rcases ordinals e mem with eq | eq <;> rw [eq]
  · exact ⟨59, 616, by decide +kernel, zero⟩
  · exact ⟨60, 618, by decide +kernel, one⟩

/-- The premise of `read_child` holds for each listed constructor after one
further compression, so that theorem is not vacuous over a good replay. -/
theorem child_opened (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∀ root j name, (root, j, name) ∈ children → ∃ (call : J0.Call) (x : J0.Digest),
      K.ExportCore.SetupReplay arena params (call :: log) ∧ ¬J0.Bad (call :: log) ∧
      Child arena (call :: log) root j x := by
  intro root j name mem
  obtain ⟨header, node, head, opening⟩ := headers_checked _ mem
  have opening := inputs_absorbed replay opening
  rw [List.map_cons, word_eq replay head] at opening
  obtain ⟨mid, first⟩ : ∃ mid, ⟨J0.zero, address![54,1,0,ofNat j], mid⟩ ∈ log := by
    cases opening with
    | step first _ => exact ⟨_, first⟩
  obtain ⟨x, unused⟩ := Infinite.exists_notMem_finset (J0.zero :: log.map Call.out).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at unused
  refine ⟨⟨mid, (arena root).toList, x⟩, x,
    ⟨replay.literal, fun i l r h => .tail _ (replay.step i l r h), replay.root⟩, ?_,
    .step (.tail _ first) (.step (.head _) .done)⟩
  rintro (⟨c, mem, out⟩ | ⟨c, mem, e, mem', out, apart⟩)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact unused.1 out
    · exact good (.inl ⟨c, mem, out⟩)
  · rcases List.mem_cons.mp mem with rfl | mem <;> rcases List.mem_cons.mp mem' with rfl | mem'
    · simp at apart
    · exact unused.2 e mem' out.symm
    · exact unused.2 c mem out
    · exact good (.inr ⟨c, mem, e, mem', out, apart⟩)

/-! Controls: the checks reject a wrong numeric component, a wrong ordinal,
a recursor read as an ordinary address, and a recursor of another block. -/

set_option maxRecDepth 10000 in
example : addressOk generated (.str (.num (.str (.str (.str .anonymous "_private") "Init")
    "Prelude") 1) "isValidChar_UInt32") 7317 = false := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

set_option maxRecDepth 10000 in
example : memberOk generated [1,0,1,0,0,0,0] (.str (.str .anonymous "Or") "inl") 2767 = false := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

set_option maxRecDepth 10000 in
example : addressOk generated (.str (.str .anonymous "Nat") "rec") 1749 = false := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

set_option maxRecDepth 10000 in
example : linkOk generated 614 3121 = false := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

end VLean.EndToEnd.ReservedNames.Catalog
