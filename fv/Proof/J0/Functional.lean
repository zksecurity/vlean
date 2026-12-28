import Batteries.Tactic.OpenPrivate
import Proof.J0.Game

/-! The shared permutation gives each input pair a unique output.
This property also holds on runs with repeated digests. -/

set_option autoImplicit false
namespace VLean.J0

def Functional (log : Log) : Prop :=
  ∀ x ∈ log, ∀ y ∈ log, x.left = y.left → x.right = y.right → x.out = y.out

open private unpack_inj from Proof.J0.Game

theorem functional_logOf (p : Equiv.Perm EndToEnd.Block) (seen : Finset EndToEnd.Block) :
    Functional (Encoding.logOf p seen) := by
  intro x hx y hy left right
  obtain ⟨u, _, rfl⟩ := (Encoding.mem_logOf p seen x).mp hx
  obtain ⟨v, _, rfl⟩ := (Encoding.mem_logOf p seen y).mp hy
  have same : u = v := Prod.ext ((unpack_inj _ _).mp left) ((unpack_inj _ _).mp right)
  rw [same]

end VLean.J0
