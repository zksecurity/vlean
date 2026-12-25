import Proof.EndToEnd.Readback.Match.Point
import Proof.EndToEnd.Readback.Reserved.Assignment

/-! The labels chosen for the setup and the permissions never include
`sorryAx`. A label is a number, a name from the finite tables, or the name
of a recursor. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Encoder Recursors
open ConLeche (Name sorryAxName)
open private stem suffix_prefix from Proof.EndToEnd.Readback.Recursors.Assignment

variable {arena : Nat → Vector F 8} {log : Log} {d : J0.Digest} {a : Name}

set_option maxRecDepth 8000 in
private theorem tables_total : names.all (fun e => e.2 != sorryAxName) &&
    children.all (fun e => e.2.2 != sorryAxName) &&
    Permissions.names.all (· != sorryAxName) = true := by
  decide +kernel

theorem Requested.ne_sorry (w : Requested arena log d a) : a ≠ sorryAxName := by
  have total := tables_total
  simp only [Bool.and_eq_true] at total
  obtain ⟨⟨first, second⟩, third⟩ := total
  rcases w with (⟨_, mem, _⟩ | ⟨_, _, mem, _⟩) | listed
  · exact bne_iff_ne.mp (List.all_eq_true.mp first _ mem)
  · exact bne_iff_ne.mp (List.all_eq_true.mp second _ mem)
  · exact bne_iff_ne.mp (List.all_eq_true.mp third _ listed.listed)

/-- `ReservedNames.assign` takes its labels from this function. -/
theorem base_ne_sorry (arena : Nat → Vector F 8) (functional : Functional log) (i : Nat) :
    (base arena functional).nameAt log i ≠ sorryAxName := by
  intro eq
  rcases (base arena functional).cases_name log i with bare | ⟨_, _, n, _, _, child⟩
  · have found : initial arena log i = sorryAxName := bare.symm.trans eq
    rcases initial_cases arena log i with num | ⟨_, w, _⟩
    · rw [found] at num
      cases num
    · exact w.ne_sorry found
  · have simple' : stem sorryAxName = true := by decide
    rw [← eq, child, stem, suffix_prefix n] at simple'
    cases simple'

end VLean.EndToEnd.ReservedNames
