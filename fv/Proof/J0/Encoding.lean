import Spec.EndToEnd
import Proof.J0.Reference.Boundary

set_option autoImplicit false
namespace VLean.J0.Encoding

/-- The game uses exactly eight limbs. The local J0 relations use lists. -/
def unpack (d : EndToEnd.Digest) : Digest := d.toList

/-- The J0 exporter checks the register inventory, at most 1024 slots
and maximum log height 19 (crates/vlean-join/examples/export_j0_vk.rs). -/
def recursiveCircuit : Swirl.RecursiveCircuit where
  circuit := Generated.circuit
  compressBus := Generated.compressBus
  stockLimit := 1024 * 2^19
  pvBus := Generated.pvBus
  preHashBus := Generated.preHashBus
  cachePort := some ⟨Generated.cachedCommitBus, 3, 0, 0⟩
  lookupBuses := [Generated.rangeBus, Generated.powerBus]

end VLean.J0.Encoding
