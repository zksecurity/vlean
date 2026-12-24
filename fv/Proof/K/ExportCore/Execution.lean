import Proof.K.ExportCore.SetupReplay
import Proof.K.SetupLogged

/-! Obtain the CORE header and all quotient payloads directly from the
shared setup execution, including the negative parameter slots. -/

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl EndToEnd
open J0.Encoding (logOf mem_logOf call unpack)

attribute [local irreducible] setupParams SetupData.literals SetupData.steps SetupData.roots

theorem setupReplay_of_mem_support {p : Equiv.Perm Block} {params : Array F}
    {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ arena, SetupReplay arena params (logOf p seen) := by
  obtain ⟨arena, digests, preserve, rows, roots, rfl⟩ := setupParams_logged_of_mem_support h le
  refine ⟨fun i => arena[i]?.getD zero, ?_, ?_, ?_⟩
  · intro i d hd
    rw [preserve i d hd]
    rfl
  · intro i l r row
    obtain ⟨a, b, ha, hb, exposed, out⟩ := (rows i l r row).inputs
    refine (mem_logOf _ _ _).mpr ⟨_, exposed, ?_⟩
    simp [ha, hb, out, call, unpack, Vector.toList_zipWith]
  · intro i node root limb
    obtain ⟨d, value, atNode⟩ := setup_mapM_lookup roots root
    have slots := signedParams_slots_of_lookup value limb
    rw [atNode, ← Nat.add_assoc]
    exact slots

theorem setupLogged_of_mem_support {p : Equiv.Perm Block} {params : Array F}
    {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) : SetupLogged params (logOf p seen) := by
  obtain ⟨_, replay⟩ := setupReplay_of_mem_support h le
  exact SetupLogged.of_replay layout_checked replay

end VLean.K.ExportCore
